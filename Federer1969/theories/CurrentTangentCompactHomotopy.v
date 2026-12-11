(** Federer (1969), 4.3.16, pp. 456–457. The actual compact
    affine homotopy is a small rectifiable filling when the endpoint
    displacement is small and the boundary segments avoid W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP CurrentDomain CurrentSpaces
  CurrentBoundary CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation
  CurrentMassFiniteAlgebra CurrentIntegrationCriterion
  IntegralCurrentClassesUP
  IntegralCurrentUnionGroups IntegralCurrentUnionInclusions TopologicalGroupUP
  CurrentFiniteMassRepresentation FlatCurrentsUP CurrentLocallyFlatBoundary
  FlatCurrentFinite NormClassOneUP NormRegularity NormRegularityOperations
  CurrentCompactMajorantApproximationUP CurrentFlatLipschitzPushforwardSealed
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainMass
  CurrentLipschitzAffineChainSupport CurrentLipschitzAffineHomotopyFormula
  CurrentAffineSegmentHull AdmissibleDeformationChainRectifiableReduction
  AdmissibleDeformationIntervalProductRectifiable
  CurrentAffineConstantWeightBound
  CurrentTangentLocalFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentCompactHomotopy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation UX := (@setT X).
Local Notation UY := (@setT Y).
Local Notation hX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation A k := (@current_space R h2 n UX hX k).
Local Notation B k := (@current_space R h2 p UY hY k).
Local Notation MX k := (@CurrentMass.value R h2 n k UX hX).
Local Notation MY k := (@CurrentMass.value R h2 p k UY hY).
Local Notation sptX k := (@current_support R h2 n UX hX k).
Local Notation sptY k := (@current_support R h2 p UY hY k).
Local Notation RectX k := (@is_rectifiable_current R h2 n UX hX k).
Local Notation RectY k := (@is_rectifiable_current R h2 p UY hY k).
Local Notation Flat k := (@is_flat_current R h2 n k UX hX).
Local Notation bdX k := (@current_boundary R h2 n k UX hX).
Local Notation bdY k := (@current_boundary R h2 p k UY hY).
Variables f g : X -> Y.
Hypotheses (hf : @is_locally_metric_lipschitz R XT YT UX f)
  (hg : @is_locally_metric_lipschitz R XT YT UX g).
Local Notation image := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation band := (fun (_ : R) (_ : X) _ _ => (Logic.I : True)).
Local Notation F k Q hQ := (@CurrentFlatLipschitzPushforward.value R h2
  n p k UX UY hX hY f image hf Q hQ).
Local Notation G k Q hQ := (@CurrentFlatLipschitzPushforward.value R h2
  n p k UX UY hX hY g image hg Q hQ).
Local Notation H k Q hQ := (@CurrentLipschitzAffineChain.value R h2
  n p k UX UY hX hY f g hf hg Q hQ band).

(** Source for [current_tangent_compact_homotopy_mass]: the
    estimate from 4.1.14, p. 371, applied in 4.3.16, p. 457,
    with common constant differential bound and displacement on
    the support of the cutting current. *)
Lemma current_tangent_compact_homotopy_mass k (Q : A k) (hQ : Flat k Q)
    (L e : R) :
  RectX k Q -> 0 <= L ->
  @is_current_ae_differential_majorant R n p UX f (fun _ => L) ->
  @is_current_ae_differential_majorant R n p UX g (fun _ => L) ->
  (forall x, sptX k Q x -> NY (g x - f x) <= e) ->
  RectY (1 + k)%N (H k Q hQ) /\
  (MY (1 + k)%N (H k Q hQ) <= (e * L ^+ k)%:E * MX k Q)%E.
Proof.
move=> hR hL hFD hGD hDisp.
split.
  exact: (@current_lipschitz_affine_chain_rectifiable R h2 n p UX UY
    hX hY f g hf hg k Q hQ band
    (@current_time_product_rectifiable_law_holds R h2 n) hR).
have hQM := (rectifiable_current_is_flat_finite_mass hR).2.
have [mass [_ eMass]] := current_finite_mass_value hQM.
have hT := @current_finite_mass_representation R h2 n k UX hX Q hQM.
have hSigma : norm_class_zero NX (fun t : R^o => `|t|) UX (fun _ => L).
  apply: (@norm_class_zeroP R X R^o NX (fun t : R^o => `|t|)
    hNX (@scalar_absolute_value_norm R) UX (fun _ => L)).1.
  exact: (@norm_class_constant R X R^o NX (fun t : R^o => `|t|)
    hNX (@scalar_absolute_value_norm R) UX L 0%N hX).
have hMass := (@current_lipschitz_affine_chain_mass R h2 n p k UX UY
  hX hY f g image image hf hg (fun _ => L) hSigma hFD hGD Q hQ hQM band).2 hT.
apply: le_trans hMass _.
rewrite eMass -EFinM.
apply: (@current_original_variation_bounded_integral R h2 n k UX hX
  Q hT mass (e * L ^+ k) _ eMass)=> x hx.
exact: (ler_wpM2r (exprn_ge0 _ hL) (hDisp _ hx)).
Qed.

(** Source for [current_tangent_positive_compact_homotopy_near]:
    the 4.3.16 filling of 4.3.17(1), pp. 457–458. The boundary
    homotopy is disjoint from the relatively compact target W. *)
Lemma current_tangent_positive_compact_homotopy_near j (Q : A j.+1)
    (hQ : Flat j.+1 Q) (W : set YT) (delta : R) :
  RectY (1 + j.+1)%N (H j.+1 Q hQ) ->
  (MY (1 + j.+1)%N (H j.+1 Q hQ) < delta%:E)%E ->
  (forall t x, 0 <= t <= 1 -> sptX j (bdX j Q) x ->
    ~ W ((1 - t) *: f x + t *: g x)) ->
  @current_local_flat_near R h2 p j.+1 W delta
    (G j.+1 Q hQ - F j.+1 Q hQ).
Proof.
move=> hRect hMass hOff.
pose hBd := @flat_current_boundary R h2 n j UX hX Q hQ.
pose H0 := H j.+1 Q hQ.
pose H1 := H j (bdX j Q) hBd.
have e := @current_lipschitz_affine_homotopy_positive_formula R h2 n p
  UX UY hX hY f g image image hf hg j Q hQ band.
change (G j.+1 Q hQ - F j.+1 Q hQ = bdY j.+1 H0 + H1) in e.
exists (0 : B j.+1), H0; split.
  exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 p
    j.+1 UY hY)).
split; first exact hRect.
split.
  by rewrite (@current_mass_zero R h2 p j.+1 UY hY) add0e.
rewrite e subr0 (addrC (bdY j.+1 H0) H1) addrK.
move=> y hy.
have [t [x [ht [hx <-]]]] :=
  @current_lipschitz_affine_chain_support R h2 n p j UX UY hX hY
    f g hf hg (bdX j Q) hBd band y hy.
exact: hOff t x ht hx.
Qed.
End CurrentTangentCompactHomotopy.
