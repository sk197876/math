(** Giusti (2003), section 10.2, decomposition before
    Proposition 10.2. Subtract the zero-trace comparison
    from the original solution. Their common weak load cancels
    and the difference has the smooth harmonic representative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates FieldCoordinateFunctional EuclideanCoordinateMetric
  InnerProductUP InnerMetric InnerNorm InnerNormedTopology InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric Hom Bilinear
  FiniteNormMetricPolish HomCompositionDeterminant
  NormDifferentialUP EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  SymmetricForms EllipticSystemForms CurrentMapDifferential
  ClassOneWeakHarmonic EllipticInwardBalls ConstantEllipticHarmonic CoveringFamilyUP EllipticL2 RestrictedIntegralIdentity
  TotalScalarLpUP MeasureAlmostUP MeasureAlmostBasic.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import InteriorHomogeneousRepresentative BoundaryWeakComparisonSubtraction
  BoundaryTraceDifferenceMoment BoundaryScalarProjectionMoment.
From Giusti2003 Require Import InteriorFiniteMomentLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHomogeneousComparison.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (z : E) (r : R).
Hypothesis hr : 0 < r.
Local Notation U := (metric_open_ball z r).
Local Notation hU := (@elliptic_euclidean_ball_interior R m z r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation wd u F i j := (@has_weak_derivative R m U hU 1%N
  (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (e i) j)).
Variable A : S_m H R^o 2.
Hypothesis hA : is_strongly_elliptic_form A.
Local Notation a := (elliptic_form_value A).

Lemma giusti_10_32_hom_difference_entry (P Q : H) (i : 'I_m) (j : 'I_k) :
  (P-Q) (e i) j = P (e i) j-Q (e i) j.
Proof. by rewrite -[(-Q)]scaleN1r hom_addE hom_scaleE scaleN1r !ffunE. Qed.

Theorem giusti_10_32_interior_homogeneous_comparison
    (u v : X -> Y) (F G : X -> H) a0 a1 b0 b1 :
  MY u a0 -> MY v a1 -> MH F b0 -> MH G b1 ->
  (forall i j, wd u F i j) -> (forall i j, wd v G i j) ->
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => a (F x) (D phi x)) s /\ I (fun x => a (G x) (D phi x)) s) ->
  exists w : X -> Y, is_constant_elliptic_harmonic U A w /\
    measure_almost_everywhere mu [set x : E | w x=u x-v x /\ D w x=F x-G x].
Proof.
move=> hu hv hF hG hU0 hV0 hEq.
pose w0 x := u x-v x.
pose H0 x := F x-G x.
have hSepV := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH (inner_norm_real_norm hH) _ _ hBasis.
have [a2 [hY0 _]] := @giusti_10_25_field_difference_moment R E Y _ hY mu hm hSepV u v a0 a1 hu hv.
have [b2 [hH0 _]] := @giusti_10_25_field_difference_moment R E H _ hH mu hm hSepH F G b0 b1 hF hG.
pose mass := (@euclidean_unit_ball_volume R m)*r^+m.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hMassE : mu setT=mass%:E.
  by rewrite /measure_restrict setIT; exact: (@elliptic_open_ball_measure R m z r hr).
have hL j : total_scalar_lp mu 1%E (fun x => w0 x j).
  pose p := @field_coordinate_functional R k j.
  have [q [_ [_ hP]]] := @giusti_10_3_scalar_projection_square R E Y _ hY mu hm p
    (hom_linear p) (@euclidean_coordinate_norm_bound R k j) w0 a2 hY0.1 hY0.2.
  exact: (@giusti_10_32_scalar_quadratic_to_integrable R E mu hm mass _ hMass0 hMassE hP).
have hDer i j : wd w0 H0 i j.
  have h := @giusti_10_32_subtract_weak_derivatives R m U hU 1%N
    (gt_one_coordinate_multiindex i) _ _ _ _ (hU0 i j) (hV0 i j).
  have e0 : (fun x => w0 x j) = fun x => u x j-v x j.
    by apply: funext=> x; rewrite /w0 !ffunE.
  have e1 : (fun x => H0 x (e i) j) = fun x => F x (e i) j-G x (e i) j.
    by apply: funext=> x; rewrite /H0 giusti_10_32_hom_difference_entry.
  by rewrite e0 e1.
have hWeak phi : is_elliptic_system_test U phi ->
    is_measure_subset_integral Leb U (real_total_integrand (fun x => a (H0 x) (D phi x))) 0%E.
  move=> ht.
  have [s [hs hV]] := hEq phi ht.
  have h := @real_total_integral_subtract R E mu hm _ _ _ _ hs hV.
  rewrite subrr in h.
  have hUmeas := @elliptic_open_ball_measurable R m z r.
  apply: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUmeas).1.
  apply: (measure_integral_graph_equivalent _ h)=> x q.
  by rewrite !real_total_integrand_graph /H0 (bilBl (elliptic_form_symmetric_bilinear A).1).
have [w [hW [_ hRep]]] := @giusti_10_28_interior_homogeneous_representative R m k z r A w0 H0
  b2 hr hA hL hDer hH0.1 hH0.2 hWeak.
exists w; split; first exact hW.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hRep)=> x [hVal hGrad].
exact: (conj (esym hVal) (esym hGrad)).
Qed.
End InteriorHomogeneousComparison.
