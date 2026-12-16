(** MK2, Lemma 7.6. Localize the continuous representatives in
    Gilbarg--Trudinger Theorem 7.19 to apply the weak-to-classical
    derivative argument in Giusti Section 3.12. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormedTopology InnerMetric HilbertFormCompactness Hom
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormClassHigherLocal NormClassHigherDerivative NormClassHigherRestriction
  NormClassZeroScalarProduct NormOpenDomainLaws NormBoundedLinearTopology
  EuclideanLebesgueDimensions FiniteCoordinates EllipticRadiusCutoff CompactSupportFunctionUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic
  MeasureLpAlmostEquality TotalScalarLpUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction
  BoundaryWeakDerivativeAgreement SobolevContinuousWeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContinuousSobolevPlateau.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation C0 W f := (norm_class_zero NX NS W f).
Local Notation C1 W f D := (is_norm_class_one_field NX NS W f D).
Local Notation Weak a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation ex := (@coordinate_basis R m).

Lemma mk2_7_6_continuous_plateau_representative (a : T) (s r : R) (f : X -> R^o) :
  0 < s -> s < r -> C0 (B a r) f ->
  exists g : X -> R^o, C0 setT g /\ forall x, B a s x -> g x=f x.
Proof.
move=> hs hsr hF.
pose delta := (r-s)/2.
have hd : 0 < delta by rewrite /delta divr_gt0 ?subr_gt0 ?ltr0n.
have hGap : delta < r-s by rewrite /delta; lra.
have [phi [t [hClass [_ [hOne [hK [hKU _]]]]]]] :=
  @elliptic_radius_cutoff_exists R m a s r delta hs hd hGap.
pose K := @real_function_support R XT phi.
pose g (x : X) := phi x*:f x.
exists g; split; last by move=> x hx; rewrite /g (hOne x (ltW hx)) scale1r.
have hPhi : C0 setT phi := norm_class_continuous (hClass 0%N).
have hPhiU := @norm_class_zero_open_restriction R X R^o NX NS
  setT (B a r) phi (fun _ _ => Logic.I) (hB a r) hPhi.
have hG := @norm_class_zero_scalar_product R X R^o NX NS GS (B a r) phi f hPhiU hF.
apply: norm_class_zero_local=> x _.
case: (pselect (B a r x))=> hx.
- exists (B a r); split; first exact hx.
  split; first by move=> y _.
  exact hG.
have hKC : @closed XT K := compact_closed (@metric_hausdorff R XT) hK.
have hOpen : @open XT (~` K) := closed_openC hKC.
have hI y (hy : ~ K y) : norm_domain_interior NX (~` K) y.
  apply: (@norm_domain_interior_neighbourhood R X NX GX (~` K) y).2.
  by rewrite openE in hOpen; exact: hOpen y hy.
have hZero : C0 (~` K) (fun _ : X => (0:R^o)).
  move=> y hy; split; first exact: hI.
  move=> e he; exists 1; split; first exact: ltr01.
  by move=> z _ _; rewrite subrr normr0.
exists (~` K); split; first by move=> h; exact: hx (hKU x h).
split; first by move=> y _.
apply: (norm_class_zero_domain_agreement _ hZero)=> y hy.
by rewrite /g (@real_function_zero_off_support R XT phi y hy) scale0r.
Qed.
Theorem mk2_7_6_continuous_weak_gradient_on_ball (a : T) (s r p : R)
    (u : X -> R^o) (w : 'I_m -> X -> R^o) :
  0 < s -> s < r -> 1 < p ->
  C0 (B a r) u -> L (B a r) p u ->
  (forall i, C0 (B a r) (w i) /\ L (B a r) p (w i) /\ Weak a r i u (w i)) ->
  exists (v : X -> R^o) (D : X -> Hom X R^o),
    C1 (B a s) v D /\ (forall x, B a s x -> v x=u x) /\
    forall x i, B a s x -> D x (ex i)=w i x.
Proof.
move=> hs hsr hp hu0 hu hW.
pose U := B a s.
pose V := B a r.
have hSub : U `<=` V by move=> x hx; exact: lt_trans hx hsr.
have hUM := @gt_ball_lebesgue_measurable R m a s.
have hEq (f g : X -> R^o) : (forall x, U x -> f x=g x) ->
    measure_almost_everywhere (mu U) [set x : T | f x=g x].
  move=> h; apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  exact (h x hx).
have hFix (f : X -> R^o) : C0 V f -> L V p f ->
    exists g : X -> R^o, C0 setT g /\ L U p g /\ (forall x, U x -> f x=g x).
  move=> hF0 hF.
  have [g [hG hg]] := @mk2_7_6_continuous_plateau_representative a s r f hs hsr hF0.
  have hLocal := (@gt_ball_lp_restriction R m a p s r f (ltW hp) (ltW hsr) hF).1.
  have hE := hEq f g (fun x hx => esym (hg x hx)).
  have hAlmost : measure_almost_equal (mu U) (total_scalar_function f) (total_scalar_function g).
    apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hE)=> x hx.
    by exists (f x); split=> //; rewrite hx.
  have hLp := (@total_scalar_lp_finite_equivalence R T (mu U) (hm U) p f).1 hLocal.
  have hG' := @measure_lp_function_almost_equal R T R^o NS GS (mu U) (hm U) p _ _ hLp hAlmost.
  exists g; split; first exact hG.
  split; first exact: ((@total_scalar_lp_finite_equivalence R T (mu U) (hm U) p g).2 hG').
  by move=> x hx; symmetry; exact: hg.
have [v [hv0 [hv hvE]]] := hFix u hu0 hu.
have [wv hWV] := choice (fun i : 'I_m => hFix (w i) (hW i).1 (hW i).2.1).
have hWeak i : C0 setT (wv i) /\ L U p (wv i) /\ Weak a s i v (wv i).
  have [h0 [hS hE]] := hWV i.
  split; first exact h0.
  split; first exact hS.
  have hRest := @giusti_10_3_weak_derivative_restrict R m U V (hB a s) (hB a r) hSub
    1%N (gt_one_coordinate_multiindex i) _ _ (hW i).2.2.
  exact (@giusti_10_3_weak_derivative_almost_agreement R m U (hB a s) hUM
    1%N (gt_one_coordinate_multiindex i) _ _ _ _ hRest (hEq _ _ hvE) (hEq _ _ hE)).
have [D [hD hDcoord]] := @giusti_3_12_continuous_weak_derivative R m U p (hB a s) hUM hp
  v wv hv0 hv hWeak.
exists v,D; split; first exact hD.
split; first by move=> x hx; symmetry; exact: hvE.
by move=> x i hx; rewrite hDcoord -(hWV i).2.2.
Qed.
End ContinuousSobolevPlateau.
