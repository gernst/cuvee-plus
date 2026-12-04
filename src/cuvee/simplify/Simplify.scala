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

  // the formula simplified: its normal form (see Normalize) simplified in context (see round), as long as it changes,
  // since a round may give formulas that are no longer in normal form, e.g. an atom decided to true
  def simplify(config: Config, state: State, phi: Expr): Expr =
    val phi_ = round(config, state, Normalize.normalize(phi))
    if phi_ == phi
    then phi
    else simplify(config, state, phi_)

  // one contextual round over a formula in normal form: each entry of each clause simplified in the context of the
  // others; for now, the formula as it is
  def round(config: Config, state: State, phi: Expr): Expr =
    phi
