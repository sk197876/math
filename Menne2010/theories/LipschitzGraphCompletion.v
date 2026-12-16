(** Menne (2010), proof of Theorem 2.5(1), p. 375.
    The closure of the graph is a Lipschitz function on the closure
    of the original domain, with the original Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import CompleteMetricUP PartialFunctionUP
  PartialMetricLipschitz PartialLipschitzClosureUP PartialLipschitzClosureSealed
  PartialLipschitzClosureLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphClosure.
Variables (R : realType) (X Y : metricType R).
Variables (D : set X) (f : X -> Y) (L : R).
Hypothesis complete_Y : is_complete_metric_space Y.
Hypothesis nonnegative_L : 0 <= L.
Hypothesis lip_f : forall x y, D x -> D y -> mdist (f x) (f y) <= L * mdist x y.
Local Notation G := [set p : X * Y | D p.1 /\ f p.1 = p.2].

Local Lemma closure_graph_limit_exists a :
  closure D a -> exists b, closure G (a, b).
Proof.
move=> ha.
pose F := within D (nbhs a).
have PF : ProperFilter F := within_nbhs_proper ha.
have PFf : ProperFilter (f @ F) := fmap_proper_filter f PF.
have hC : cauchy (f @ F).
  apply/(cauchyP (f @ F))=> e he.
  have denom : 0 < 1 + L by rewrite ltr_pwDl.
  pose d := e / (1 + L) / 2.
  have hd : 0 < d by rewrite /d !divr_gt0.
  have nb : nbhs a (ball a d) := nbhsx_ballx a d hd.
  have [x [hx near_x]] := ha _ nb.
  exists (f x).
  suff : nbhs a [set z | D z -> ball (f x) e (f z)] by [].
  apply: filterS nb=> z near_z hz.
  rewrite ballEmdist /=.
  apply: le_lt_trans (@lip_f x z hx hz) _.
  have triangle := metric_triangle x a z.
  rewrite (metric_sym x a) in triangle.
  move: near_x near_z; rewrite !ballEmdist /= => near_x near_z.
  have xz : mdist x z < e / (1 + L) by rewrite /d in near_x near_z; lra.
  apply: (le_lt_trans (_ : L * mdist x z <= (1 + L) * mdist x z)).
    by apply: ler_wpM2r; rewrite ?mdist_ge0 ?lerDr.
  by rewrite mulrC -ltr_pdivlMr.
have [b hb] := @complete_Y (f @ F) PFf hC.
exists b; rewrite closureEcvg.
pose p x := (x, f x).
have proper_pair : ProperFilter (p @ F) := @fmap_proper_filter X _ p F PF.
exists (p @ F)=> //.
split.
- exact: cvg_pair (cvg_within D) hb.
- move=> U contains_G.
  suff : nbhs a [set x | D x -> U (x, f x)] by [].
  by apply: nearW=> x hx; apply: contains_G; split.
Qed.

Theorem menne_closed_lipschitz_graph :
  exists g : X -> Y,
    (forall x, D x -> g x = f x) /\
    (forall x y, closure D x -> closure D y ->
      mdist (g x) (g y) <= L * mdist x y) /\
    closure G = [set p : X * Y | closure D p.1 /\ g p.1 = p.2].
Proof.
have single x y z : G (x, y) -> G (x, z) -> y = z.
  by move=> /= [_ <-] [_ <-].
pose P : partial_function X Y :=
  @Build_partial_function X Y (fun x y => G (x, y)) single.
have hP : is_partial_metric_lipschitz_bound P L.
  split; first exact: nonnegative_L.
  move=> x y u v hx hy.
  change (D x /\ f x = u) in hx.
  change (D y /\ f y = v) in hy.
  by move: hx hy=> [hx <-] [hy <-]; exact: (@lip_f x y hx hy).
pose C := PartialLipschitzClosure.value hP.
have hC := PartialLipschitzClosure.laws hP.
have bound_C := partial_lipschitz_closure_bound hC hP.
pose g x := if pselect (exists y, partial_function_graph C x y) is left h
  then sval (cid h) else f x.
have g_mem x : closure D x -> partial_function_graph C x (g x).
  move=> hx; rewrite /g; case: pselect=> [h|hn].
  - exact: svalP (cid h).
  - exfalso; apply: hn.
    have [y hy] := closure_graph_limit_exists hx.
    by exists y; apply: (hC x y).2.
exists g; split; first last.
  split.
  - move=> x y hx hy.
    have [_ slope] := bound_C.
    exact (@slope x y (g x) (g y) (@g_mem x hx) (@g_mem y hy)).
  - apply/seteqP; split.
    + move=> [x y] hxy.
      have hxy' := (hC x y).2 hxy.
      have x_cl : closure D x.
        have : closure (partial_function_domain P) x.
          apply: (partial_lipschitz_closure_domain_subset hC).
          by exists y.
        apply: closureS=> w [v [hw _]]; exact: hw.
      split; first exact: x_cl.
      exact (@partial_function_single_valued X Y C x (g x) y
        (@g_mem x x_cl) hxy').
    + move=> [x y] /= [hx <-].
      exact ((hC x (g x)).1 (@g_mem x hx)).
move=> x hx.
have hxf : partial_function_graph C x (f x).
  apply: (hC x (f x)).2; by apply: subset_closure; split.
exact (@partial_function_single_valued X Y C x (g x) (f x)
  (@g_mem x (subset_closure hx)) hxf).
Qed.

End GraphClosure.
