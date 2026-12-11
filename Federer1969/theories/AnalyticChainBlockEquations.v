(** Federer (1969), 4.2.28, p. 433. The analytic equations,
    cutoff zero set and relative openness of the original block. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness FiniteCoordinates NormAnalyticLocal
  NormRegularity NormClassZeroNonzeroLocus FunctionalAnalyticSubmanifoldUP
  FunctionalAnalyticManifold AnalyticSubmanifoldUP EuclideanSubmanifoldUP
  EuclideanSubmanifoldComponents ConnectedComponentRelativeClosure
  FiniteAnalyticVarietyUP FiniteAnalyticVarietyRelativeClosed
  SubmanifoldCountablyRectifiable CountablyRectifiableHigherDegreeNull
  HausdorffMeasure AnalyticChainOrientationField AnalyticChainBlockOrientation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainBlockEquations.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Equations := ('I_(n - m) -> X -> R).
Local Notation Presentation := (@is_functional_analytic_presentation R n m).
Local Notation FiniteVariety := (@is_finite_analytic_variety R X NX hNX).

(** Source for [analytic_block_equation_variety]: the original
    Var(U,{f_(m+1),...,f_n}) of Federer 4.2.28, p. 433. *)
Definition analytic_block_equation_variety (U : set X) (f : Equations) :=
  [set x | U x /\ forall i, f i x = 0].

(** Source for [analytic_block_cutoff_variety]: the original
    zero set of g on U in Federer 4.2.28, p. 433; its germ coincides
    with that of {g = 0} at every point of U. *)
Definition analytic_block_cutoff_variety (U : set X) (g : X -> R) :=
  [set x | U x /\ g x = 0].

(** Source for [analytic_block_equation_data]: the two original
    zero sets in Federer 4.2.28, p. 433 are finite analytic
    varieties of U. The block is relatively open in the first,
    and its boundary within U lies in the cutoff zero set. *)
Theorem analytic_block_equation_data (U S : set X) (a : X)
    (f : Equations) (g : X -> R) :
  Presentation U S f g -> S a ->
  let B := @connected_component XT S a in
  let H := analytic_block_equation_variety U f in
  let Z := analytic_block_cutoff_variety U g in
  [ /\ FiniteVariety U H, FiniteVariety U Z,
    @relatively_open_set XT H B &
    U `&` (@closure XT B `\` B) `<=` Z ].
Proof.
move=> hP ha B H Z.
have [hmn [hU [hF [hG [hE hInd]]]]] := hP.
have hH : FiniteVariety U H.
  split; first exact hU.
  by exists (Finite.clone 'I_(n - m) _), f; split.
have hZ : FiniteVariety U Z.
  split; first exact hU.
  exists (Finite.clone 'I_1 _), (fun _ => g); split; first by move=> i.
  move=> x; split; first by move=> [hx hg]; split=> // i.
  by move=> [hx hg]; split; last exact: hg ord0.
have hS := (@functional_analytic_presentation_exists R n m U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have hBS := @connected_component_sub XT S a.
have [O [hO eB]] := @analytic_block_component_relatively_open R n m U S a hS.
pose V := [set x | U x /\ g x != 0].
have hV : @open XT V.
  exact: (@norm_class_zero_nonzero_locus_open R X R^o NX NS hNX hNS U g
    (norm_class_continuous (norm_analytic_class_all_orders hG 0%N))).
have eS : S = H `&` V.
  apply/seteqP; split=> x.
  - move=> /hE [hx [hf hg]]; split; first exact: conj hx hf.
    split; first exact hx.
    by apply/eqP.
  move=> [[hu hf] [_ hg]]; apply/hE; split=> //.
  by split=> //; move/eqP: hg.
constructor=> //.
- exists (V `&` O); split; first exact: openI hV hO.
  rewrite /B eB eS; apply/seteqP; split.
  + by move=> x [[hx hv] ho]; split; last split.
  + by move=> x [hx [hv ho]]; split; first split.
- have [C [hC eH]] := finite_analytic_variety_relative_closed_form hH.
  have hBC : B `<=` C.
    move=> x hx; have hxH : H x.
      have hxS := hBS x hx.
      by rewrite eS in hxS; exact hxS.1.
    by rewrite eH in hxH; exact hxH.2.
  have hClosure : @closure XT B `<=` C.
    have hIncl := @closureS XT B C hBC.
    rewrite -((@closure_id XT C).1 hC) in hIncl.
    exact hIncl.
  move=> x [hxU [hxC hxNot]]; split; first exact hxU.
  apply: contrapT=> hNonzero.
  have hxH : H x by rewrite eH; split; [exact hxU | exact: hClosure x hxC].
  have hxS : S x.
    rewrite eS; split; first exact hxH.
    by split; [exact hxU | apply/eqP].
  exact: hxNot (@connected_component_relative_closure XT S a ha x
    (conj hxS hxC)).
Qed.

(** Source for [analytic_block_higher_hausdorff_null]:
    the nullity H^(m+1)(B) used in Federer 4.2.28, p. 433
    follows from the original analytic component's manifold charts. *)
Lemma analytic_block_higher_hausdorff_null (U B : set X) :
  @is_functional_analytic_block R n m U B ->
  @hausdorff_measure R IT m.+1 B = 0%E.
Proof.
move=> [S [hS [a [_ ->]]]].
apply: (@countably_rectifiable_higher_degree_null R n m m.+1 _ (ltnSn m)).
apply: (@submanifold_countably_rectifiable R n m 1%N _ (leqnn 1)).
apply: (@euclidean_submanifold_component R n m 1%N S a).
exact: analytic_submanifold_class_one
  (functional_analytic_submanifold_analytic hS).
Qed.
End AnalyticChainBlockEquations.
