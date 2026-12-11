(** Federer (1969), 4.1.7, pp. 356–358, and 4.3.17(2), p. 457.
    Local agreement identifies actual variation on the open germ.
    The compact cut has precisely the mass on its closed carrier. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentMassSealed
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentPointwiseRepresentation CurrentSupportAgreement
  CurrentRepresentableLinear CurrentSupportNegate
  CurrentVariationSubadditive CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions
  NuRepresentativePlaneRestriction NormalTopCoefficient MeasureBasic
  MeasureRestriction MeasurePushforward MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLocalMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Variable hFull : forall x, Full x -> norm_domain_interior NX Full x.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rep :=
  (@is_integration_representable_current R h2 n m Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hT).

(** Source for [current_tangent_locally_rectifiable_representable]:
    the local current of 4.3.17 has the actual variation of 4.1.7.
    Each ordinary compact rectifiable germ is represented and the
    pointwise representation theorem supplies the global witness. *)
Lemma current_tangent_locally_rectifiable_representable (T : C) :
  @is_locally_rectifiable_current R h2 n Full hFull m T -> Rep T.
Proof.
move=> hTR.
apply: (@current_pointwise_representation R h2 n m Full hFull T) => b hb.
have [S [hS hNear]] := @hTR b hb.
have hSP := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hS).2.
have [W [hW [hBW [hWU hA]]]] := @current_agreement_near_point R h2 n m
  Full hFull T S b hb hNear.
exists W; split; first exact hW.
split; first exact hBW.
split; first exact hWU.
by exists S.
Qed.

(** Source for [current_tangent_germ_variation_le]: the variation
    of the represented difference is carried by its actual
    support, by 4.1.7. Thus the original mass on any subset of an
    ordinary agreement germ obeys the variation comparison. *)
Lemma current_tangent_germ_variation_le (T S : C) (hT : Rep T) (hS : Rep S)
    (A : set XT) : A `<=` ~` spt (T - S) -> (Gamma S hS A <= Gamma T hT A)%E.
Proof.
move=> hOff.
pose D := S - T.
have hD := @represented_current_difference R h2 n m Full hFull S T hS hT.
have e : T + D = S by rewrite /D addrCA subrr addr0.
have hTD : Rep (T + D) by rewrite e.
have hBound := @current_variation_subadditive R h2 n m Full hFull
  T D hT hD hTD (@set_val XT Full @^-1` A).
have eBound : (Gamma (T + D) hTD A <= Gamma T hT A + Gamma D hD A)%E.
  rewrite !current_open_ambient_variation_actual /measure_pushforward.
  exact hBound.
clear hBound.
have hNull := @current_open_ambient_variation_carried R h2 n m Full
  hFull D hD.
have hm := @current_open_ambient_variation_measure R h2 n m Full
  hFull D hD.
have hA : Gamma D hD A = 0%E.
  apply: (@measure_null_subset R XT (Gamma D hD) hm A (~` spt D) _ hNull).
  by move=> x hx; rewrite /D -opprB current_support_negate; exact: hOff x hx.
rewrite hA adde0 in eBound.
move: hTD eBound; rewrite e => hTD eBound.
by rewrite (Prop_irrelevance hS hTD).
Qed.

(** Source for [current_tangent_germ_variation]: equality on an
    ordinary germ implies equality of the original variation on
    each set in that germ, by 4.1.7, pp. 357–358. *)
Lemma current_tangent_germ_variation (T S : C) (hT : Rep T) (hS : Rep S)
    (A : set XT) : A `<=` ~` spt (T - S) -> Gamma S hS A = Gamma T hT A.
Proof.
move=> hOff; apply/eqP; rewrite eq_le; apply/andP; split.
- exact: (@current_tangent_germ_variation_le T S hT hS A hOff).
apply: (@current_tangent_germ_variation_le S T hS hT A).
by move=> x hx; rewrite -opprB current_support_negate; exact: hOff x hx.
Qed.

(** Source for [current_tangent_rectifiable_closed_cut]: the original
    restriction to a closed set, 4.1.7, p. 356, leaves the current
    unchanged on an open subset and has the precise restricted mass. *)
Lemma current_tangent_rectifiable_closed_cut (T : C) (hT : Rep T)
    (A W : set XT) : Rect T -> closed A -> open W -> W `<=` A ->
  exists S : C, Rect S /\ M S = Gamma T hT A /\ spt (T - S) `<=` ~` W.
Proof.
have eh : hFull = @normal_top_base_interior R n := Prop_irrelevance _ _.
subst hFull; move=> hTR hA hW hWA.
pose S := @nu_closed_restriction R h2 n m T hT A hA.
have hSR := @nu_closed_restriction_rectifiable R h2 n m T hT A hA hTR.
have hSP := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hSR).2.
exists S; split; first exact hSR.
split.
- rewrite -(@current_open_ambient_variation_total R h2 n m Full
    (@normal_top_base_interior R n) S hSP).
  by rewrite (@nu_closed_restriction_variation R h2 n m T hT A hA hSP)
    /measure_restrict setIT.
apply: (@nu_closed_restriction_remainder_support R h2 n m T hT A hA
  (~` W) (open_closedC hW)) => x _.
case: (pselect (W x))=> hx; [left|right]; last exact hx.
exact: hWA x hx.
Qed.
End CurrentTangentLocalMass.
