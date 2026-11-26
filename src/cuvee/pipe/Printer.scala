package cuvee.pipe

import scala.annotation.targetName

import cuvee.core._

trait Printer:
  def lines(res: Result): List[String]
  def lines(cmd: Cmd): List[String]
  def lines(typ: Type): List[String]
  def lines(expr: Expr): List[String]
  def lines(prog: Prog): List[String]

  @targetName("Printer.linesOfCmds")
  def lines(cmds: List[Cmd]): List[String] =
    for cmd <- cmds; line <- lines(cmd)
    yield line

  @targetName("Printer.linesOfTypes")
  def lines(types: List[Type]): List[String] =
    for typ <- types; line <- lines(typ)
    yield line

  @targetName("Printer.linesOfExprs")
  def lines(exprs: List[Expr]): List[String] =
    for expr <- exprs; line <- lines(expr)
    yield line

  @targetName("Printer.linesOfProgs")
  def lines(progs: List[Prog]): List[String] =
    for prog <- progs; line <- lines(prog)
    yield line

object Printer:
  // the width of the lines that the output is laid out for, set by -linewidth (see Config)
  var width = 80

  // whether the printers of Dafny and Boogie use unicode, i.e., subscripts for indices (x₀), ⌊S⌋ for butlast(S),
  // and ω for placeholders, cleared by -no-unicode (see Config)
  var unicode = true

  object default extends Printer:
    def lines(res: Result) = List(res.toString)
    def lines(cmd: Cmd) = List(cmd.toString)
    def lines(typ: Type) = List(typ.toString)
    def lines(expr: Expr) = List(expr.toString)
    def lines(prog: Prog) = List(prog.toString)

  object silent extends Printer:
    def lines(res: Result) = Nil
    def lines(cmd: Cmd) = Nil
    def lines(typ: Type) = Nil
    def lines(expr: Expr) = Nil
    def lines(prog: Prog) = Nil
