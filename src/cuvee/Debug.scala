package cuvee

object Debug:
  // modules for which debug output is enabled, see command line option -debug
  var modules: Set[String] = Set()

  // the message is computed only if debugging is enabled for `what`
  def info(what: String, msg: => String) =
    if modules.contains(what)
    then System.err.println("[" + what + "] " + msg)

  // counters of events of the engine, -debug stats: incremented where they occur, reported and reset per command by
  // the transform that owns them (see Prove), e.g. the rounds of the simplifier and the attempts of rules by the kind
  // of their pattern; counting is skipped unless enabled, since the events are frequent
  val counts = collection.mutable.Map[String, Long]()

  // the counters of a command that has not finished when the run ends, e.g. by a timeout, are reported at exit
  var hooked = false

  def count(what: => String, n: Long = 1) =
    if modules.contains("stats")
    then
      if !hooked then
        hooked = true
        Runtime.getRuntime.addShutdownHook(new Thread(() => stats("unfinished", -1)))
      val key = what
      counts(key) = counts.getOrElse(key, 0L) + n

  // the counters as one line per counter, sorted, and reset
  def stats(label: String, millis: Long) =
    if modules.contains("stats")
    then
      System.err.println("[stats] " + label + " (" + millis + " ms)")
      for (key, n) <- counts.toList.sortBy(_._1)
      do System.err.println("[stats]   " + key + " " + n)
      counts.clear()

  // a step from `before` to `after`, where ~> starts the second line,
  // such that both terms begin at the same column after the prefix [what]
  def step(what: String, before: => String, after: => String) =
    if modules.contains(what)
    then
      val prefix = "[" + what + "] "
      System.err.println(prefix + before + "\n" + " " * (prefix.length - 3) + "~> " + after)

trait Debug:
  def apply(msg: String, info: Any*): Throwable

  def raise[A](msg: String, info: Any*) =
    throw apply(msg, info*)

  def report[A](msg: String, info: Any*)(f: => A): A =
    try f
    catch
      case cause: Throwable =>
        throw apply(msg, info*).initCause(cause)

case class Error(msg: String, info: Any*) extends Throwable with core.Result:
  override def toString =
    "Error(" + msg + "," + info.mkString(",") + ")"

object Error extends Debug:
  // the error itself, not just a Throwable, so it can also be reported as a result
  override def apply(msg: String, info: Any*): Error =
    new Error(msg, info*)
