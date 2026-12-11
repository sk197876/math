(** Federer (1969), 4.2.28, p. 434. The analytic hulls of the
    current support and boundary support at their original
    centre, expressed at zero for 3.4.8(11). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  FiniteCoordinates FiniteDualDimension SetGermUP SetGermSealed
  SetGermExistence SetGermOrder AnalyticGermRing GermVanishingSealed
  GermVanishingIdeal AnalyticDepthSealed AnalyticVarietyGermUP
  IdealVarietyGermUP IdealVarietyGermSealed IdealVarietyVanishingLaws
  AnalyticGermNoetherian CommutativeIdealUP FiniteAnalyticVarietyUP
  AnalyticSetLocalDepth AnalyticChainBlockTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainLocalSupportHull.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation G := (@set_germ_space XT 0).
Local Notation A := [the comNzRingType of (@analytic_germ_ring R X NX hNX 0)].
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation depth := (@AnalyticDepth.value R X ip hB n e he (dual_basis he)).
Local Notation germ := (@set_germ XT 0).
Local Notation shift := (@analytic_block_translate_set R n).

(** Source for [analytic_chain_local_support_hull]: the germ
    var[ideal gamma_a(spt T)] used in Federer 4.2.28, p. 434
    is an actual finite analytic variety with the prescribed
    local ideal depth, and contains the original support germ. *)
Lemma analytic_chain_local_support_hull (Z : set X) (a : X) :
  let sigma := germ (shift a Z) in
  exists hI : @is_finitely_generated_commutative_ideal A (ideal sigma),
    let alpha := @IdealVarietyGerm.value R X NX hNX 0 _ hI in
    [ /\ @is_analytic_variety_germ R X NX hNX 0 alpha,
      set_germ_subset sigma alpha &
      depth (ideal alpha) = @analytic_set_local_depth R n Z a ].
Proof.
move=> sigma.
have hNoeth := @finite_analytic_germ_ring_noetherian R X NX hNX n e 0 he.
have hI := hNoeth (ideal sigma)
  (@analytic_set_ideal_ring_laws R X NX hNX 0 sigma).
exists hI.
constructor.
- exact: (@ideal_variety_germ_is_variety R X NX hNX 0 _ _
    (@IdealVarietyGerm.laws R X NX hNX 0 _ hI)).
- exact: (@set_germ_in_variety_of_its_ideal R X NX hNX 0 sigma hI).
by rewrite (@vanishing_ideal_variety_recovery R X NX hNX 0 sigma hI).
Qed.

(** Source for [analytic_chain_local_closed_support_empty_germ]:
    when the centre does not belong to the relatively closed
    boundary support in Federer 4.2.28, p. 434, its germ is empty. *)
Lemma analytic_chain_local_closed_support_empty_germ (W Z : set X) a :
  @open XT W -> W a -> ~ Z a ->
  (exists C : set X, @closed XT C /\ Z = W `&` C) ->
  germ (shift a Z) = germ set0.
Proof.
move=> hW ha hZa [C [hC eZ]].
have hCa : ~ C a by move=> hx; apply: hZa; rewrite eZ; split.
pose V := shift a (W `&` ~` C).
have hV : @open XT V := @analytic_block_translate_open R n a _
  (openI hW (closed_openC hC)).
have hV0 : V 0 by change ((W `&` ~` C) (a + 0)); rewrite addr0; split.
apply/set_germ_equality_original.
exists V; split; first exact hV.
split; first exact hV0.
apply/seteqP; split; last by move=> x [].
move=> x [hx [hxW hxC]].
have hz : Z (a + x) := hx.
change (~ C (a + x)) in hxC.
rewrite eZ in hz.
by case: (hxC hz.2).
Qed.
End AnalyticChainLocalSupportHull.
