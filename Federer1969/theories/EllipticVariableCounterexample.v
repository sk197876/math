(** Federer (1969), 5.2.3, p. 536: continuous bounded
    uniformly strongly elliptic coefficients can give
    negative integrated gradient energy in two or more
    dimensions on both sides. The construction uses the
    selected two-by-two minor and a compact smooth test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanRankOneInner EuclideanRankOneOperatorPairing
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions EuclideanBallVolume
  CoordinateProjection InnerProductUP InnerNorm InnerMetric HilbertFormCompactness OrthonormalFamilies
  NormMetric RealNormUP NormRegularity NormClassOneUP NormClassZeroBilinear NormClassZeroArithmetic
  NormClassZeroScalarProduct NormCompactFunctionBound NormCompactScalarSummability
  CompactSupportFunctionUP SmoothCompactSet CurrentMapDifferential
  CountableOpenBaseUP CoveringFamilyUP MetricClosedBalls BorelRegularMeasureUP
  SymmetricForms SymmetricOperatorNorm SymmetricOperatorNormUP
  FiniteInnerSymmetricFormBounds HomCompositionDeterminant
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  RealSubsetIntegralGraph RealTotalCharacteristicBounds
  EllipticSystemForms EllipticTestGradient EllipticCompactEnergy EllipticCoefficientContinuity
  EllipticMinorForm EllipticTwoForm EllipticInnerTwoForm EllipticAffineCoefficient
  EllipticMinorReferenceTest EllipticGradientMinorZero EllipticMinorEnergy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section VariableCounterexample.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m.+2).
Local Notation Y := (R_n R k.+2).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m.+2).
Local Notation hY := (@euclidean_inner_productP R k.+2).
Local Notation hH := (@euclidean_hom_inner_productP R m.+2 k.+2).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Q := (@euclidean_hom_inner_product R m.+2 k.+2).
Local Notation mu := (@euclidean_lebesgue_measure R m.+2).
Local Notation int := (fun (g : T -> R) (a : R) => is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation D := (@current_map_differential R m.+2 k.+2 setT).
Local Notation ex := (@coordinate_basis R m.+2).
Local Notation ey := (@coordinate_basis R k.+2).
Variables (i0 i1 : 'I_m.+2) (j0 j1 : 'I_k.+2).
Hypotheses (hi : i0 != i1) (hj : j0 != j1).
(** Source for [entry]: the coordinate evaluations of the two gradient
    columns appearing in the minor on p. 536 of Federer 5.2.3. *)
Local Definition entry (i : 'I_m.+2) (j : 'I_k.+2) : Hom H R^o :=
  hom_of_linear (inner_coordinate hH (euclidean_rank_one_hom (ex i) (ey j))).

(** Source for [entryE]: the rank-one inner-product evaluation extracts
    entry (i,j) of the gradient, as used in Federer 5.2.3, p. 536. *)
Local Lemma entryE i j (L : H) : entry i j L = L (ex i) j.
Proof.
rewrite /entry hom_of_linearE inner_coordinateE.
rewrite (inner_symmetric hH L (euclidean_rank_one_hom (ex i) (ey j))).
by rewrite euclidean_rank_one_operator_pairing euclidean_inner_symmetric euclidean_inner_basis.
Qed.
Local Notation a := (entry i0 j0).
Local Notation b := (entry i1 j0).
Local Notation d := (entry i0 j1).
Local Notation e := (entry i1 j1).
Local Notation minor := (elliptic_quadratic_minor a b d e).
Local Notation pol := (elliptic_minor_polarization a b d e).

(** Source for [elliptic_variable_negative_energy_exists]:
    the example in Federer 5.2.3, p. 536, that prevents
    the removal of the lower-order summand in general. *)
Theorem elliptic_variable_negative_energy_exists :
  exists (A : X -> S_m H R^o 2) (alpha : X -> Y) (M z : R),
    1<=M /\
    is_elliptic_coefficient_continuous NX GH setT A /\
    (forall x, is_strong_ellipticity_bound (A x) 1 /\
      (symmetric_operator_norm GH.1 NR (A x)<=M%:E)%E) /\
    (forall y theta, is_elliptic_system_test setT theta ->
      exists s, is_elliptic_energy setT (fun _=>A y) (D theta) (D theta) s /\
        is_elliptic_gradient_square setT (D theta) s) /\
    is_elliptic_system_test setT alpha /\
    is_elliptic_energy setT A (D alpha) (D alpha) z /\ z<0.
Proof.
have [alpha [hAlpha hOne]] := @elliptic_minor_reference_test_exists R m k i0 i1 j0 j1 hi.
have [I [hI hIb]] := @elliptic_inner_two_form_exists R H Q hH.
have [K hK] := @elliptic_two_form_exists R H pol (elliptic_minor_polarization_bilinear a b d e).
pose beta (x : X) := minor (D alpha x).
have hPolarScalar (u v w z : R) : u*v+v*u-w*z-z*w = 2*(u*v-w*z) by ring.
have hPol v : elliptic_form_value K v v = 2 * minor v.
  rewrite (hK v v).
  exact (hPolarScalar (a v) (e v) (b v) (d v)).
have hB0 : norm_class_zero NX NR setT beta.
  have hG := elliptic_gradient_hilbert_continuous (hAlpha.1 1%N).
  have hP := @norm_class_zero_bilinear R X H H R^o NX NH NH NR GH GH GR
    (elliptic_form_value K) (elliptic_constant_form_bilinear_bound K) setT (D alpha) (D alpha) hG hG.
  have hE : beta = (fun x=> (1/2:R)*:(elliptic_form_value K (D alpha x) (D alpha x) : R^o)).
    apply: funext=> x; rewrite hPol /beta.
    change (minor (D alpha x) = (1/2:R) * (2 * minor (D alpha x))).
    by rewrite mulrA divfK ?mul1r // pnatr_eq0.
  rewrite hE.
  exact (@norm_class_zero_scale R X R^o NX NR GR setT
    (fun x=>elliptic_form_value K (D alpha x) (D alpha x)) (1/2) hP).
have [C [hCC [_ hOff]]] := hAlpha.2.
have hCN := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m.+2)) hCC.
change (@compact NT ((fun x : X => x) @` C)) in hCN.
rewrite image_id in hCN.
have hDOff := @elliptic_test_gradient_support R m.+2 k.+2 alpha C hCC hOff.
have hEntry0 (L : Hom H R^o) : L 0 = 0.
  by rewrite -(hom_as_linearE L) linear0.
have hMinorZero (L0 L1 L2 L3 : Hom H R^o) : elliptic_quadratic_minor L0 L1 L2 L3 0 = 0.
  by rewrite /elliptic_quadratic_minor (hEntry0 L0) (hEntry0 L1) (hEntry0 L2) (hEntry0 L3) !mul0r subrr.
have hBOff x : ~ C x -> beta x=0.
  move=> hx.
  exact (eq_trans (congr1 minor (hDOff x hx)) (hMinorZero a b d e)).
pose C0 := @Build_smooth_compact_set R X NX GX setT C (fun _ _=>Logic.I) hCN.
have hSq0 : norm_class_zero NX NR setT (fun x=>beta x^+2).
  have hSqE : (fun x=>beta x^+2) = (fun x=>beta x*:(beta x : R^o)) by apply: funext=> x; rewrite expr2.
  rewrite hSqE; exact (@norm_class_zero_scalar_product R X R^o NX NR GR setT beta beta hB0 hB0).
have hSqOff (x : X) : ~C x -> beta x^+2=0.
  by move=> hx; rewrite (hBOff x hx) expr0n.
pose hm := euclidean_lebesgue_is_measure R m.+2.
have [p hp] := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m.+2) (@euclidean_distribution_measure_compact_finite R m.+2)
  C0 (fun x=>beta x^+2) hSq0 hSqOff.
pose B := [set x : T | NX (x-0)<1].
have hBetaOne x : B x -> beta x = 1.
  move=> hx; have [hL hR] := hOne x hx.
  have hDiag j : ey j j = 1 by rewrite /coordinate_basis ffunE eqxx.
  have hCross : ey j1 j0=0 by rewrite /coordinate_basis ffunE (negbTE hj).
  have hA1 : a (D alpha x) = 1 :=
    eq_trans (@entryE i0 j0 (D alpha x)) (eq_trans (congr1 (fun v : Y=>v j0) hL) (hDiag j0)).
  have hE1 : e (D alpha x) = 1 :=
    eq_trans (@entryE i1 j1 (D alpha x)) (eq_trans (congr1 (fun v : Y=>v j1) hR) (hDiag j1)).
  have hB0' : b (D alpha x) = 0 :=
    eq_trans (@entryE i1 j0 (D alpha x)) (eq_trans (congr1 (fun v : Y=>v j0) hR) hCross).
  have hAE := congr2 (fun s t : R=>s*t) hA1 hE1.
  have hBD := congr1 (fun s : R=>s*d (D alpha x)) hB0'.
  have hOneZero (z : R) : 1*1-0*z = 1 by rewrite mul1r mul0r subr0.
  exact (eq_trans (congr2 (fun s t : R=>s-t) hAE hBD) (hOneZero _)).
have hBE : B = metric_open_ball (0:T) 1.
  apply: funext=> x; apply: propext.
  change ((NX (x-0)<1) <-> (mdist (0:T) x<1)).
  by rewrite inner_metric_distanceE -opprB inner_normN.
have hBm : measure_measurable mu B.
  have hBallM := @borel_regular_open_measurable R [the topologicalType of T] mu
    (euclidean_lebesgue_borel_regular R m.+2) (metric_open_ball (0:T) 1)
    (@metric_open_ball_open R T 0 1).
  by rewrite hBE.
have hP0 : 0<p.
  have hPosOn (x : T) : B x -> (1:R) <= beta x^+2.
    by move=> hx; rewrite (hBetaOne x hx) expr1n.
  have hLower := @real_total_integral_level_lower_bound R T mu hm B (fun x=>beta x^+2) p%:E
    (1:R) hBm ltr01 hp (fun _=>sqr_ge0 _) hPosOn.
  have hB0' : B = [set x : T | NX x<1].
    apply: funext=> x; apply: propext.
    change ((NX (x-0)<1) <-> (NX x<1)).
    by rewrite subr0.
  have hVol : mu B = (euclidean_unit_ball_volume R m.+2)%:E.
    rewrite hB0'; exact: (euclidean_unit_ball_volumeE R m.+2).1.
  rewrite mul1e hVol lee_fin in hLower.
  exact: lt_le_trans (euclidean_unit_ball_volumeE R m.+2).2 hLower.
have hTotal v (g : T -> R) := @real_subset_integral_total R T mu setT g g v%:E
  (fun _ _=>erefl _) (fun _ h=>False_rect _ (h Logic.I)).
have [_ [dAlpha [_ hdAlpha]]] := @elliptic_compact_constant_energy R m.+2 k.+2 I alpha hAlpha.
have hDInt := (hTotal dAlpha (fun x=>NH (D alpha x)^+2)).1 hdAlpha.
pose gamma := dAlpha/(2 * p)+1.
have hg : dAlpha/(2 * p)<gamma by rewrite /gamma ltrDl ltr01.
pose A x := (I+(- (gamma * beta x))*:K)%R.
have hAffineScalar (u c0 v : R) : u+(-c0)*(2*v) = u-2*c0*v by ring.
have hA x v : elliptic_form_value (A x) v v = NH v^+2-2 * (gamma * beta x) * minor v.
  rewrite /A /elliptic_form_value sform_addE sform_scaleE.
  change (elliptic_form_value I v v + (-(gamma * beta x)) * elliptic_form_value K v v =
    NH v^+2 - 2 * (gamma * beta x) * minor v).
  rewrite (hI v v) -(inner_norm_sqr hH v) (hPol v).
  exact (hAffineScalar (NH v^+2) (gamma * beta x) (minor v)).
have [cK [hcK hKBound]] := @finite_inner_symmetric_form_bounded R H R^o Q hH NR GR.1
  _ _ (@hom_rank_one_baseP R X Y m.+2 k.+2 ex (@coordinate_basisP R m.+2) ey (@coordinate_basisP R k.+2)) 2 K.
have hKFin : (symmetric_operator_norm GH.1 NR K<=cK%:E)%E.
  apply/(symmetric_operator_norm_bound _ _ _)=> t ht.
  apply: le_trans (hKBound t) _.
  have hProd : (\prod_(i < 2) NH (tnth t i))<=1.
    have h : (\prod_(i < 2) NH (tnth t i)) <= \prod_(i < 2) (1:R).
      apply: ler_prod=> i _; apply/andP; split.
      - exact: inner_norm_nonnegative.
      - exact: ht i.
    by rewrite big1_eq in h.
  have h := ler_wpM2l hcK hProd.
  by rewrite mulr1 in h.
have hScalar0 := @norm_class_zero_scale R X R^o NX NR GR setT beta (-gamma) hB0.
have hScale x : (-gamma)*:(beta x : R^o) = - (gamma * beta x).
  by change ((-gamma) * beta x= - (gamma * beta x)); rewrite mulNr.
have hC0 : norm_class_zero NX NR setT (fun x=> -(gamma * beta x)).
  have heq : (fun x=> (-gamma)*:(beta x : R^o)) = (fun x=> -(gamma * beta x)) by apply: funext=> x; exact: hScale.
  by rewrite -heq.
have [L [hL hLBound]] := @norm_class_zero_compact_bounded R X R^o NX NR GX GR setT C
  (fun x=> -(gamma * beta x)) hCN (fun _ _=>Logic.I) hC0.
have hL0 x : setT x -> `|-(gamma * beta x)|<=L.
  move=> _; case: (pselect (C x))=> hx; first exact: hLBound.
  rewrite (hBOff x hx) mulr0 oppr0 normr0; exact: ltW hL.
have [hBound hCont] := @elliptic_affine_coefficient_continuous R X H NX NH GH setT I K
  (fun x=> -(gamma * beta x)) 1 cK L hcK hIb hKFin hL0 hC0.
have [hFrozen [hNegative hNegSign]] := @elliptic_minor_energy_sign R T H Q hH a b d e mu hm
  (D alpha) A dAlpha p gamma hA hDInt hp hP0 hg.
have hExact y theta : is_elliptic_system_test setT theta ->
    exists s, is_elliptic_energy setT (fun _=>A y) (D theta) (D theta) s /\
      is_elliptic_gradient_square setT (D theta) s.
  move=> hTest.
  have [_ [s [_ hs]]] := @elliptic_compact_constant_energy R m.+2 k.+2 I theta hTest.
  have hDT := (hTotal s (fun x=>NH (D theta x)^+2)).1 hs.
  have hMin0 := @elliptic_gradient_coordinate_minor_zero R m.+2 k.+2 theta i0 i1 j0 j1 hTest.
  have hMinE : (fun x : T=>minor (D theta x))=
      (fun x : T=>D theta x (ex i0) j0 * D theta x (ex i1) j1 -
                  D theta x (ex i1) j0 * D theta x (ex i0) j1).
    apply: funext=> x.
    pose dTheta := D theta x.
    have hAE := congr2 (fun r s : R=>r*s) (@entryE i0 j0 dTheta) (@entryE i1 j1 dTheta).
    have hBD := congr2 (fun r s : R=>r*s) (@entryE i1 j0 dTheta) (@entryE i0 j1 dTheta).
    exact (congr2 (fun r s : R=>r-s) hAE hBD).
  rewrite -hMinE in hMin0.
  have hF := hFrozen y (D theta) s hDT hMin0.
  exists s; split; last exact: hs.
  exact: (hTotal s (fun x=>elliptic_form_value (A y) (D theta x) (D theta x))).2 hF.
exists A,alpha,(1+L * cK),(dAlpha-2 * gamma * p); split.
- rewrite lerDl; exact: mulr_ge0 (ltW hL) hcK.
split; first exact: hCont.
split.
- move=> y; split; last exact: hBound y Logic.I.
  split; first exact: ltr01.
  move=> theta hTest.
  have [s [hB hS]] := hExact y theta hTest.
  exists s,s; split=> //; by split=> //; rewrite mul1r.
split; first exact: hExact.
split; first exact: hAlpha.
split; last exact: hNegSign.
exact: (hTotal (dAlpha-2 * gamma * p) (fun x=>elliptic_form_value (A x) (D alpha x) (D alpha x))).2 hNegative.
Qed.
End VariableCounterexample.
