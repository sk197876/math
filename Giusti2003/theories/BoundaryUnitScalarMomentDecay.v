(** Giusti (2003), section 10.2, equations (10.23)–(10.24).
    On the small half-cube, integrate the bound for a continuous
    gradient coordinate and apply the mean-minimising inequality
    to its Lipschitz bound. The moments agree with those of the
    original weak gradient by almost-everywhere equality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  EllipticScalarGradient EllipticScalarWordModuli NormClassOneUP NormDifferentialConvexBound NormClassZeroTotalMeasurable
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence ScalarCountableEmbedding SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  FiniteBorelProductRestriction RestrictedFunctionMeasurability TotalScalarLpUP
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  TotalScalarMeasurability RealPower RealPowerContinuity.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration
  BoundaryHalfCubeOscillation BoundaryScalarPairingMoment.
From Giusti2003 Require Import BoundaryHalfCubeBallInclusions BoundaryUnitScalarGradientRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUnitScalarMomentDecay.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation U r := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation l := m./2.
Local Notation d := l.+2.
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD0 u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*1)) 0%N u F).
Local Notation s := (a^+l.+1*a^+d.+1).
Local Notation radius := (s / (2 * m%:R)).
Local Notation mass t := (t*(2*t)^+n).

Theorem giusti_10_23_unit_scalar_moments :
  exists C0 C1 : R, 0 <= C0 /\ 0 <= C1 /\
  forall (u : X -> Y) (F : X -> H) b, TD0 u F -> I (Q 1) (sq F) b ->
  forall t, 0 < t -> t <= radius -> forall i j,
  let f := coord F i j in
  exists af bf cf,
    I (Q t) f af /\ I (Q t) (fun x => (f x)^+2) bf /\
    I (Q t) (fun x => (f x-af/mass t)^+2) cf /\
    bf <= C0*t^+m*b /\ cf <= C1*t^+m.+2*b.
Proof.
have [C [hC hReg]] := @giusti_10_22_unit_continuous_gradient_coordinates R n k A M0 c a hMC hc ha ha1 hA hRank.
pose c0 := (2:R)^+n*C^+2.
pose c1 := (4*(2:R)^+n* m%:R)*(m%:R*C^+2).
have hC0 : 0 <= c0 by rewrite /c0 mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?ler0n.
have hC1 : 0 <= c1 by rewrite /c1 !mulr_ge0 ?sqr_ge0 ?exprn_ge0 ?ler0n.
exists c0,c1; split=> //; split=> // u F b hData hb t ht htR i j f.
have hs : 0 < s by rewrite mulr_gt0 ?exprn_gt0.
have hQ := subset_trans (@giusti_10_7_half_cube_nested R n _ _ htR)
  (@giusti_10_22_small_half_cube_in_half_ball R n s hs).
have [v [Dv [hEq [hV0 [hV [hVB hDB]]]]]] := @hReg u F b hData hb i j.
pose P := real_power b (2:R)^-1.
pose B := C*P.
pose L := Num.sqrt (m%:R : R)*B.
have hB : 0 <= B := mulr_ge0 hC (real_power_nonnegative _ _).
have hL : 0 <= L := mulr_ge0 (sqrtr_ge0 _) hB.
have hLip := @norm_differential_convex_bound R X R^o NX NS GX GS (U s) (Q t) v L
  (@giusti_10_7_half_cube_convex R n t) hL.
have hLip' x y : Q t x -> Q t y -> `|v x-v y| <= L*NX (x-y).
  apply: hLip=> z hz.
  exists (Dv z); split.
  - exact: (@norm_class_one_differential R X R^o NX NS (U s) v Dv hV z (hQ z hz)).
  move=> w; apply: le_trans (@elliptic_scalar_gradient_apply_bound R m (Dv z) w) _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative hX w) _ _
    (@elliptic_scalar_gradient_coordinates_bound R m (Dv z) B hB (hDB z))).
have hAM : mu (Q t) setT= (mass t)%:E.
  by rewrite /measure_restrict setIT; exact: (@giusti_10_7_half_cube_volume R n t ht).2.
have hConst b0 : I (Q t) (fun _ => b0) (b0*mass t).
  have h := @finite_measure_constant_integral R E (mu (Q t)) (hM (Q t)) (mass t) b0 hAM.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hvC := @norm_class_zero_total_measurable R X R^o NX NS GX GS Leb hm
  (@euclidean_distribution_measure_open R m) v hV0.
have hvM := @measurable_function_for_restricted_measure R E ST Leb hm (Q t) _ hvC.
have hvR := @scalar_real_integrand_measurable R E (mu (Q t)) (hM (Q t)) v hvM.
have hvS := @giusti_10_3_square_of_measurable R E (mu (Q t)) (hM (Q t)) v hvM.
have [av [hav _]] := @real_total_dominated_integral R E (mu (Q t)) (hM (Q t)) _ _ _ hvR (hConst B) hVB.
have hSqr x : `|(v x)^+2| <= B^+2.
  have h := hVB x; rewrite -(ler_sqr (normr_ge0 (v x)) hB) -normrX in h.
  by rewrite (ger0_norm (sqr_ge0 (v x))) in h *.
have [bv [hbv _]] := @real_total_dominated_integral R E (mu (Q t)) (hM (Q t)) _ _ _ hvS (hConst (B^+2)) hSqr.
have hT := @giusti_10_7_half_cube_square_from_supremum R n t ht v B bv hB hbv (fun x _ => hVB x).
have [cv [hcv /andP[_ hCvb]]] := @giusti_10_7_half_cube_square_oscillation_from_lipschitz R n t ht
  v av bv L hL hav hbv hLip'.
have hEq' := @measure_restrict_almost_everywhere R E (mu (U s)) (hM (U s)) (Q t) _ hEq.
rewrite (@measure_restrict_nested_subset R E Leb (U s) (Q t) hQ) in hEq'.
have hTransfer (g : R -> R) b0 : I (Q t) (fun x => g (v x)) b0 -> I (Q t) (fun x => g (f x)) b0.
  move=> hI.
  apply: (@measure_integral_almost_equal R E (mu (Q t)) (hM (Q t)) _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R E (mu (Q t)) (hM (Q t)) _ _ _ hEq')=> x hx.
  by exists ((g (v x))%:E); rewrite !real_total_integrand_graph (hx : v x=f x).
have hb0 : 0 <= b.
  by move: (@total_integral_nonnegative R E (mu (Q 1)) _ _ (hM (Q 1))
    (fun x => sqr_ge0 (NH (F x))) hb); rewrite lee_fin.
have eP : P^+2=b.
  rewrite -(real_power_two (real_power_nonnegative _ _)) real_power_positive_iterate ?hb0 ?invr_gt0 ?ltr0n //.
  have hTwo : (2:R) != 0 by rewrite pnatr_eq0.
  by rewrite mulVf // real_power_one_exponent.
have eB : B^+2=C^+2*b by rewrite /B exprMn eP.
have eL : L^+2=m%:R*(C^+2*b) by rewrite /L exprMn eB sqr_sqrtr ?ler0n.
exists av,bv,cv; split; first exact: (@hTransfer idfun av hav).
split; first exact: (@hTransfer (fun z => z^+2) bv hbv).
split; first exact: (@hTransfer (fun z => (z-av/mass t)^+2) cv hcv).
split.
- have e : (2:R)^+n*t^+m*(C^+2*b)=c0*t^+m*b by rewrite /c0; ring.
  by rewrite eB e in hT.
have e : (4*(2:R)^+n* m%:R)*t^+m.+2*(m%:R*(C^+2*b))=c1*t^+m.+2*b by rewrite /c1; ring.
by rewrite eL e in hCvb.
Qed.
End BoundaryUnitScalarMomentDecay.
