(** MK2, 6.22, the constant-coefficient Legendre–Hadamard implication.
    Apply Parseval to the coordinates of the gradient and use the Fourier
    multiplier to identify the two real rank-one maps at each frequency. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP RealMetricBackground Hom FiniteCoordinates CoordinateProjection
  EuclideanLebesgueDimensions EuclideanHomInnerCharts EuclideanRankOneInner EllipticRankOneBounds
  NormRegularity NormRegularityOperations NormDifferentialUP NormClassOneUP NormPartialDerivative
  SphereIntegralOpenClass NormRegularityLinearMaps InnerProductUP DifferenceQuotientBasics CurrentMapDifferential
  FieldCoordinateFunctional ProjectedThickeningBounds MetricClosedBalls SubmanifoldCompactChartExistence
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  TensorUP Bilinear BilinearDiagonal SymmetricForms EllipticSystemForms EllipticEnergySums
  EllipticCompactEnergy EllipticGradientTestBound EllipticTestGradient
  EllipticSymbolOperator EllipticIntegrationByParts EllipticLegendreFourierPairing
  EllipticLegendreSufficiency CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierDerivative FourierVectorDerivative.
From Grafakos2014 Require Import FourierFinitePairing.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LegendrePlancherel.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation E := (fun q : I => r1 (e q.1) (v q.2)).
Local Notation Pc := (@field_coordinate_functional R k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation J := (@real_total_integrand R T).
Local Notation Int f a := (is_measure_integral mu (J f) a%:E).
Local Notation TF := (@grafakos_fourier_real_function R m).
Local Notation VF := (@grafakos_fourier_vector_function R m k).
Local Notation tau := (2*@CircularTrigonometry.half_period R).

Local Lemma bilinear_coordinate_matrix (d : H -> H -> R^o) (L M : H) :
  bilinear d ->
  d L M = \sum_(i : I) \sum_(j : I) d (E i) (E j)*(L (e i.1) i.2*M (e j.1) j.2).
Proof.
move=> hd.
have hExpand (P : H) : P = \sum_(i : I) P (e i.1) i.2 *: E i.
  transitivity (\sum_(j < m) \sum_(l < k) P (e j) l *: r1 (e j) (v l)).
    exact: (@legendre_hom_expansion R m k P).
  by rewrite pair_bigA.
rewrite {1}(hExpand L) {1}(hExpand M) (bilinear_suml hd).
apply: eq_bigr=> i _; rewrite (bilZl hd) (bilinear_sumr hd).
change (L (e i.1) i.2 * (\sum_(j : I) d (E i) (M (e j.1) j.2 *: E j)) =
  \sum_(j : I) d (E i) (E j)*(L (e i.1) i.2*M (e j.1) j.2)).
rewrite mulr_sumr; apply: eq_bigr=> j _; rewrite (bilZr hd).
change (L (e i.1) i.2*(M (e j.1) j.2*d (E i) (E j)) =
  d (E i) (E j)*(L (e i.1) i.2*M (e j.1) j.2)); ring.
Qed.

Theorem mk2_6_22_plancherel_energy (d : H -> H -> R^o) (theta : X -> Y) :
  bilinear d -> is_elliptic_system_test setT theta ->
  let D := @current_map_differential R m k setT theta in
  exists a : R, Int (fun x => d (D x) (D x)) a /\
    Int (fun xi => tau^+2*
      (d (r1 xi (VF theta xi).1) (r1 xi (VF theta xi).1)+
       d (r1 xi (VF theta xi).2) (r1 xi (VF theta xi).2))) a.
Proof.
move=> hd hTest D.
have [hTheta [K [hK [_ hOff]]]] := hTest.
have [B [hB hRadius]] := @euclidean_compact_inner_norm_bound R m K hK.
have hD := current_map_differential_class_one_field (hTheta 1%N).
have hDOff := @elliptic_test_gradient_support R m k theta K hK hOff.
change (forall x, ~ K x -> D x = 0) in hDOff.
pose p (i : I) x := D x (e i.1) i.2.
have hp (i : I) : norm_class_all_orders GX GS setT (p i).
  pose f := @coordinate_partial_value R m Y NY theta i.1.
  have hf := (@open_class_partial_smooth R m Y NY GY setT theta i.1 hTheta).1.
  have eF : (fun x => Pc i.2 (f x)) = p i.
    apply: funext=> x.
    have hdiff := @norm_class_one_differential R X Y NX NY setT theta D hD x Logic.I.
    have hpart := @norm_differential_partial R m Y NX NY GX GY setT theta x (D x) hdiff i.1.
    by rewrite /f (@coordinate_partial_valueE R m Y NY GY _ _ _ _ hpart).
  move=> l; rewrite -eF.
  apply: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS setT f (Pc i.2) l _ (hf l)).
  exists 1; split; first exact: ler01.
  by move=> y; rewrite mul1r; exact: legendre_coordinate_le_norm.
have hpOff i x : B < NX x -> p i x = 0.
  move=> hx.
  have hxK : ~ K x by move=> h; move: (lt_le_trans hx (hRadius x h)); rewrite ltxx.
  by rewrite /p (hDOff x hxK) hom_zeroE ffunE.
pose A i j := d (E i) (E j).
have [a [ha hb]] := @grafakos_2_2_14_finite_bilinear_pairing R m [the finType of I]
  p A B (ltW hB) hp hpOff.
exists a; split.
- apply: (measure_integral_graph_equivalent _ ha)=> x z.
  by rewrite !real_total_integrand_graph (bilinear_coordinate_matrix _ _ hd).
have hMultiplier (i : I) xi :
    (TF (p i) xi).1 = -(tau*xi i.1)* (VF theta xi).2 i.2 /\
    (TF (p i) xi).2 = (tau*xi i.1)* (VF theta xi).1 i.2.
  have h := @grafakos_2_2_11_vector_coordinate R m k K theta D hK hD hOff i.1 xi.
  have hR := congr1 (fun w : Y*Y => w.1 i.2) h.
  have hI := congr1 (fun w : Y*Y => w.2 i.2) h.
  move: hR hI; rewrite /grafakos_fourier_vector_function /= !ffunE=> hR hI.
  exact: conj hR hI.
pose Rf xi := (-tau) *: r1 xi (VF theta xi).2.
pose If xi := tau *: r1 xi (VF theta xi).1.
have hRe (i : I) xi : (Rf xi) (e i.1) i.2 = (TF (p i) xi).1.
  rewrite (hMultiplier i xi).1 /Rf hom_scaleE rank_one_hom_value.
  have hInner := @euclidean_inner_basis R m xi i.1.
  by rewrite euclidean_inner_symmetric hInner !ffunE scalerA mulNr.
have hIm (i : I) xi : (If xi) (e i.1) i.2 = (TF (p i) xi).2.
  rewrite (hMultiplier i xi).2 /If hom_scaleE rank_one_hom_value.
  have hInner := @euclidean_inner_basis R m xi i.1.
  by rewrite euclidean_inner_symmetric hInner !ffunE scalerA.
have hEq xi : \sum_(i : I) \sum_(j : I)
    A i j*((TF (p i) xi).1*(TF (p j) xi).1+(TF (p i) xi).2*(TF (p j) xi).2) =
    d (Rf xi) (Rf xi)+d (If xi) (If xi).
  rewrite (bilinear_coordinate_matrix (Rf xi) (Rf xi) hd)
    (bilinear_coordinate_matrix (If xi) (If xi) hd) -big_split /=.
  apply: eq_bigr=> i _; rewrite -big_split /=.
  apply: eq_bigr=> j _; by rewrite /A !hRe !hIm mulrDr.
apply: (measure_integral_graph_equivalent _ hb)=> xi z.
rewrite !real_total_integrand_graph hEq /Rf /If !(bilinear_diagonal_scale hd) sqrrN.
rewrite mulrDr.
by rewrite [tau^+2*d (r1 xi (VF theta xi).2) (r1 xi (VF theta xi).2) + _]addrC.
Qed.

Theorem mk2_6_22_legendre_hadamard_plancherel (Upsilon : S_m H R^o 2) (c : R) :
  0 < c ->
  (forall (xi : X) (y : Y),
    c*NX xi^+2*NY y^+2 <= elliptic_form_value Upsilon (r1 xi y) (r1 xi y)) ->
  is_strong_ellipticity_bound Upsilon c.
Proof.
move=> hc hRank; split=> // theta hTest D.
have [b [s [hb hs]]] := elliptic_compact_constant_energy Upsilon hTest.
exists b, s; split=> //; split=> //.
pose d (u w : H) : R^o := elliptic_form_value Upsilon u w-c*Q u w.
have hd : bilinear d := (@legendre_defect_bounded R m k Upsilon c).1.
have [a [ha hFourier]] := @mk2_6_22_plancherel_energy d theta hd hTest.
have hR xi y : 0 <= d (r1 xi y) (r1 xi y).
  rewrite /d -(inner_norm_sqr hH) elliptic_rank_one_norm_squared subr_ge0 mulrA.
  exact: hRank.
have ha0 : 0 <= a.
  apply: (@elliptic_total_integral_le R T mu hm _ _ _ _
    (@elliptic_zero_total_integral R T mu hm) hFourier)=> xi.
  exact: (mulr_ge0 (sqr_ge0 tau)
    (addr_ge0 (@hR xi (VF theta xi).1) (@hR xi (VF theta xi).2))).
pose f x := elliptic_form_value Upsilon (D x) (D x).
pose g x := NH (D x)^+2.
have hbT := (@real_subset_integral_total R T mu setT f f b%:E
  (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hb.
have hsT := (@real_subset_integral_total R T mu setT g g s%:E
  (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hs.
have hdE := real_total_integral_subtract hm hbT (real_total_integral_scale hm c hsT).
have hEq : (fun x : T => f x-c*g x) = (fun x : T => d (D x) (D x)).
  by apply: funext=> x; rewrite /f /g /d inner_norm_sqr.
rewrite hEq in hdE.
have h := EFin_inj (measure_integral_unique ha hdE).
by move: ha0; rewrite h subr_ge0.
Qed.
End LegendrePlancherel.
