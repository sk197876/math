(** Giusti (2003), section 10.2, equations (10.23)–(10.24).
    A uniform pointwise bound gives the volume factor r^m. A
    Lipschitz bound and comparison with the mean give r^(m+2). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit EllipticSymbolOperator
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  RealTotalCharacteristicBounds SummableRealFunctionUP FiniteMeasureBoundedNorm.
From Giusti2003 Require Import CampanatoMean.
From Giusti2003 Require Import BoundaryHalfCube.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeOscillation.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation Q := (@giusti_10_7_half_cube R n r).
Local Notation mu := (measure_restrict Leb Q).
Local Notation hm := (measure_restrict_is_measure hLeb Q).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation mass := (r*(2*r)^+n).

Local Lemma giusti_10_7_half_cube_mass : mu setT=mass%:E.
Proof. by rewrite /measure_restrict setIT; exact: (@giusti_10_7_half_cube_volume R n r hr).2. Qed.

Local Lemma giusti_10_7_half_cube_integral_comparison (f : X -> R) b a :
  I f b -> (forall x, Q x -> f x <= a) -> b <= a*mass.
Proof.
move=> hI hBound.
have hC := @finite_measure_constant_integral R X mu hm mass a giusti_10_7_half_cube_mass.
have hA : I (fun _ => a) (a*mass).
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  by rewrite real_total_integrand_graph.
have h := @measure_integral_monotone R X mu hm _ _ _ _ hI hA.
rewrite -lee_fin; apply: h.
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _
  (@measure_restrict_almost_everywhere_set R X Leb hLeb Q))=> x hx.
exists (f x)%:E,a%:E; split; first by apply/real_total_integrand_graph.
split; first by apply/real_total_integrand_graph.
by rewrite lee_fin; exact: hBound x hx.
Qed.

Theorem giusti_10_7_half_cube_square_from_supremum (f : X -> R) B b :
  0 <= B -> I (fun x => (f x)^+2) b ->
  (forall x, Q x -> `|f x| <= B) -> b <= (2:R)^+n * r^+m * B^+2.
Proof.
move=> hB hI hSup.
have h := @giusti_10_7_half_cube_integral_comparison (fun x => (f x)^+2) b (B^+2) hI.
have eMass : mass = (2:R)^+n*r^+m.
  by rewrite (exprMn n (2:R) r) [r^+m]exprS; ring.
have e : B^+2*mass = (2:R)^+n * r^+m * B^+2 by rewrite eMass mulrC.
rewrite -e; apply: h=> x hx.
have hSq : `|f x|^+2 <= B^+2 by rewrite (ler_sqr (normr_ge0 _) hB); exact: hSup x hx.
by rewrite -normrX (ger0_norm (sqr_ge0 (f x))) in hSq.
Qed.

Theorem giusti_10_7_half_cube_square_oscillation_from_lipschitz (f : X -> R) a b L :
  0 <= L -> I f a -> I (fun x => (f x)^+2) b ->
  (forall x y, Q x -> Q y -> `|f x-f y| <= L*NX (x-y)) ->
  exists B, I (fun x => (f x-a/mass)^+2) B /\
    0 <= B <= (4*(2:R)^+n * m%:R) * r^+m.+2 * L^+2.
Proof.
move=> hL hA hB hLip.
have hm0 : 0 < mass by rewrite mulr_gt0 ?exprn_gt0 ?mulr_gt0 ?ltr0n.
pose c : X := ((r/2)*:(@coordinate_basis R m ord0)).
have hc : Q c.
  move=> i; rewrite /c /coordinate_basis !ffunE scalar_scaleE.
  have hmid : 0 < r/2 < r.
    apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
    by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
  case: (i == ord0); first by rewrite mulr1.
  by rewrite mulr0 oppr_lt0 hr.
have [B [e [hOsc [hE hMin]]]] := @giusti_2_4_square_mean_comparison R X mu hm mass a b f
  hm0 giusti_10_7_half_cube_mass hA hB (f c).
pose K := Num.sqrt (m%:R : R)*r.
have hK : 0 <= K by rewrite /K mulr_ge0 ?sqrtr_ge0 ?ltW.
have hLK : 0 <= L*(2*K) := mulr_ge0 hL (mulr_ge0 (ler0n R 2) hK).
have hDist x (hx : Q x) : NX (x-c) <= 2*K.
  have h := @inner_norm_triangle R _ _ hX x (-c).
  rewrite inner_normN in h.
  have hX0 := @giusti_10_7_half_cube_radius R n r hr x hx.
  have hC0 := @giusti_10_7_half_cube_radius R n r hr c hc.
  apply: le_trans h _.
  have eTwo : K+K = 2*K by ring.
  by rewrite -eTwo; exact: lerD hX0 hC0.
have hPoint x (hx : Q x) : (f x-f c)^+2 <= (L*(2*K))^+2.
  have hSq : `|f x-f c|^+2 <= (L*(2*K))^+2.
    rewrite (ler_sqr (normr_ge0 _) hLK).
    exact: le_trans (@hLip x c hx hc) (@ler_wpM2l R L hL _ _ (hDist x hx)).
  by rewrite -normrX (ger0_norm (sqr_ge0 (f x-f c))) in hSq.
have hEbound := @giusti_10_7_half_cube_integral_comparison _ _ _ hE hPoint.
have eBound : (L*(2*K))^+2 * mass = (4*(2:R)^+n * m%:R) * r^+m.+2 * L^+2.
  have eK : K^+2 = m%:R*r^+2 by rewrite /K (exprMn 2) sqr_sqrtr ?ler0n.
  have eL : (L*(2*K))^+2 = L^+2*(4*K^+2) by ring.
  have eMass : mass = (2:R)^+n*r^+m.
    by rewrite (exprMn n (2:R) r) [r^+m]exprS; ring.
  by rewrite eL eK eMass [r^+m.+2]exprS [r^+m.+1]exprS; ring.
have /andP[hB0 hBE] := @giusti_2_4_mean_minimises_square R X mu hm mass a b f hm0
  giusti_10_7_half_cube_mass hA hB (f c) B e hOsc hE.
exists B; split=> //; rewrite hB0.
by rewrite -eBound; exact: le_trans hBE hEbound.
Qed.
End BoundaryHalfCubeOscillation.
