package cuvee.simplify

import cuvee.Config
import cuvee.pipe.Transform
import cuvee.core._

// the new simplifier (ideas/simplify.md): goals are formulas in one canonical normal form, simplified by a context-free
// round and contextual rounds; the other commands are kept as they are
object Simplify extends Transform:
  def apply(config: Config, state: State, prefix: List[Cmd], cmds: List[Cmd], last: Option[Cmd]): (List[Cmd], Option[Cmd]) =
    val cmds_ =
      for cmd <- cmds
      yield cmd match
        case Assert(justify, params, phi, attrs) =>
          Assert(justify, params, simplify(config, state, phi), attrs)

        case _ =>
          cmd

    (cmds_, last)

  // the formula simplified: for now its normal form only (see Normalize)
  def simplify(config: Config, state: State, phi: Expr): Expr =
    Normalize.normalize(phi)
