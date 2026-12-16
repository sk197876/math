(** Grafakos (2014), (2.2.15), p. 112.
    Fubini with the translated and dilated Gaussian gives
    the two components of the regularized inversion formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype normed_module ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Bilinear
  EuclideanLebesgueDimensions EuclideanCoordinateTopology EuclideanPositiveAffineIntegral RealMetricBackground
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic EllipticEnergySums
  TopologicalProductMaps BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  BorelRegularMeasureUP SobolevTaylorMeasurability VectorDaniellPairingMeasurability
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Grafakos2014 Require Import FourierPhase FourierDerivative FourierSummability FourierJointKernel FourierExchangePair.
From Grafakos2014 Require Import GaussianKernel GaussianFourierScaling.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianExchange.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation M := (real_line_metric R).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation TF := (@grafakos_fourier_real_function R n).
Local Notation G := (@grafakos_gaussian R n).
Local Notation K := (@grafakos_gaussian_approximate_kernel R n).
Local Notation angle := (@grafakos_fourier_angle R n).
Local Notation cos := (@grafakos_fourier_cos R n).
Local Notation sin := (@grafakos_fourier_sin R n).
Local Notation hTrig := (@CircularTrigonometry.laws R).
Local Notation hTr := (circular_trig_basic hTrig).
Variables (r : R) (t : T).
Hypothesis hr : 0 < r.
Local Notation H := (fun x : T => (G (r*:x) : M)).
Local Notation gc := (fun x : T => (H x*cos t x : M)).
Local Notation gs := (fun x : T => (H x*sin t x : M)).

Local Lemma gaussian_frequency_modulations :
  is_borel_function gc /\ summable_real_functions Leb gc /\
  is_borel_function gs /\ summable_real_functions Leb gs.
Proof.
have hScale : continuous (fun x : T => (r*:x : T)).
  apply: euclidean_map_continuous=> i.
  have e : (fun x : T => ((r*:x) i : M)) = (fun x : T => (r*x i : M)).
    by apply: funext=> x; rewrite ffunE.
  rewrite e=> x.
  apply: (@continuousM R [the topologicalType of T] (fun _ => r) _ x); first exact: cst_continuous.
  exact: (@euclidean_coordinate_continuous R n i x).
have hH : continuous H.
  by move=> x; exact: (continuous_comp (@hScale x) (@grafakos_gaussian_continuous R n (r*:x))).
have hSection : continuous (fun x : T => (x,t)).
  apply: (@topological_pair_continuous T T T id (fun _ => t)); last exact: cst_continuous.
  by move=> x; exact: cvg_id.
have hC := @borel_function_composition T TT M _ _
  (continuous_borel_function hSection) (@grafakos_fourier_joint_cos_borel R n).
have hS := @borel_function_composition T TT M _ _
  (continuous_borel_function hSection) (@grafakos_fourier_joint_sin_borel R n).
have hCB := @borel_finite_real_product R T _ _ (continuous_borel_function hH) hC.
have hSB := @borel_finite_real_product R T _ _ (continuous_borel_function hH) hS.
have hRi : 0 < r^-1 by rewrite invr_gt0.
have hI := @euclidean_positive_affine_integral R n (0:T) r^-1 G 1 hRi
  (@grafakos_gaussian_unit_integral R n).
have eH : (fun x : T => G ((r^-1)^-1*:(x-0))) = H.
  by apply: funext=> x; rewrite invrK subr0.
rewrite eH in hI.
have hDom (w : T -> M) :
    is_borel_function w -> (forall x, `|w x| <= H x) -> summable_real_functions Leb w.
  move=> hw hb.
  have hm := @sobolev_borel_scalar_integrand_measurable R T Leb hLeb
    (borel_regular_borel_measurable hLeb (@euclidean_lebesgue_borel_regular R n)) w hw.
  have [v [hv _]] := @real_total_dominated_integral R T Leb hLeb _ _ _ hm hI hb.
  by exists v.
have hBa (w : T -> M) : (forall x, `|w x| <= 1) -> forall x, `|H x*w x| <= H x.
  move=> hw x.
  have hPos := ltW (@grafakos_gaussian_positive R n (r*:x)).
  rewrite normrM (ger0_norm hPos).
  have h := @ler_wpM2l R (H x) hPos _ _ (hw x).
  by rewrite mulr1 in h.
have hc := hDom gc hCB (hBa _ (fun x => real_cosine_bound hTr (angle t x))).
have hs := hDom gs hSB (hBa _ (fun x => real_sine_bound hTr (angle t x))).
by split=> //; split=> //; split.
Qed.

Local Lemma gaussian_modulation_transform x :
  (TF gc x).1-(TF gs x).2 = K r t x /\
  (TF gc x).2+(TF gs x).1 = 0.
Proof.
have [_ [hc [_ hs]]] := gaussian_frequency_modulations.
have [a ha] := @summable_real_absolute R T Leb hLeb gc hc.
have [b hb] := @summable_real_absolute R T Leb hLeb gs hs.
have [hgcR [hgcI _]] := @grafakos_fourier_lone_integrable R n gc a hc ha x.
have [hgsR [hgsI _]] := @grafakos_fourier_lone_integrable R n gs b hs hb x.
have [hR hI] := @grafakos_2_2_11_gaussian_fourier_dilation R n r (x-t) hr.
have hAngle y : angle (x-t) y = angle x y-angle t y.
  by rewrite /grafakos_fourier_angle (bilBr (@euclidean_inner_bilinear R n)) mulrBr.
have eR y : cos (x-t) y = cos x y*cos t y+sin x y*sin t y.
  rewrite /grafakos_fourier_cos /grafakos_fourier_sin hAngle
    (circular_trig_cosine_add hTrig) (circular_trig_cosine_even hTrig) (real_sine_odd hTr).
  ring.
have eI y : sin (x-t) y = sin x y*cos t y-cos x y*sin t y.
  rewrite /grafakos_fourier_cos /grafakos_fourier_sin hAngle
    (circular_trig_sine_add hTrig) (circular_trig_cosine_even hTrig) (real_sine_odd hTr).
  ring.
have hR' := @real_total_integral_add R T Leb hLeb _ _ _ _ hgcR hgsI.
have hI' := @real_total_integral_subtract R T Leb hLeb _ _ _ _ hgsR hgcI.
have hre : Int (fun y : T => H y*cos (x-t) y) ((TF gc x).1-(TF gs x).2).
  apply: (measure_integral_graph_equivalent _ hR')=> y z.
  rewrite !real_total_integrand_graph eR.
  have e : cos x y*gc y+sin x y*gs y=H y*(cos x y*cos t y+sin x y*sin t y) by ring.
  by rewrite e.
have him : Int (fun y : T => -H y*sin (x-t) y) ((TF gs x).1+(TF gc x).2).
  have eValue : (TF gs x).1+(TF gc x).2 = (TF gs x).1-(-(TF gc x).2) by rewrite opprK.
  rewrite eValue; apply: (measure_integral_graph_equivalent _ hI')=> y z.
  rewrite !real_total_integrand_graph eI.
  have e : cos x y*gs y-sin x y*gc y = -H y*(sin x y*cos t y-cos x y*sin t y) by ring.
  by rewrite e.
split.
- exact: EFin_inj (measure_integral_unique hre hR).
rewrite addrC; exact: EFin_inj (measure_integral_unique him hI).
Qed.

Theorem grafakos_2_2_15_gaussian_exchange (f : T -> M) a :
  is_borel_function f -> summable_real_functions Leb f -> Int (fun x => `|f x|) a ->
  exists c : R, Int (fun x : T => f x*K r t x) c /\
    Int (fun x : T => H x*((TF f x).1*cos t x-(TF f x).2*sin t x)) c /\
    Int (fun x : T => H x*((TF f x).2*cos t x+(TF f x).1*sin t x)) 0.
Proof.
move=> hf hF ha.
have [hBC [hc [hBS hs]]] := gaussian_frequency_modulations.
have [b hb] := @summable_real_absolute R T Leb hLeb gc hc.
have [d hd] := @summable_real_absolute R T Leb hLeb gs hs.
have [e [k [he [he' [hk hk']]]]] := @grafakos_2_2_14_real_exchange R n f gc a b hf hBC hF hc ha hb.
have [j [v [hj [hj' [hv hv']]]]] := @grafakos_2_2_14_real_exchange R n f gs a d hf hBS hF hs ha hd.
have hSp := @real_total_integral_subtract R T Leb hLeb _ _ _ _ he hv.
have hRe := @real_total_integral_subtract R T Leb hLeb _ _ _ _ he' hv'.
have hIm := @real_total_integral_add R T Leb hLeb _ _ _ _ hk' hj'.
have hNull := @real_total_integral_add R T Leb hLeb _ _ _ _ hk hj.
have h0 : Int (fun _ : T => 0) (k+j).
  apply: (measure_integral_graph_equivalent _ hNull)=> x z.
  rewrite !real_total_integrand_graph -mulrDr (gaussian_modulation_transform x).2 mulr0.
  by [].
have e0 := EFin_inj (measure_integral_unique h0 (@elliptic_zero_total_integral R T Leb hLeb)).
exists (e-v); split.
- apply: (measure_integral_graph_equivalent _ hSp)=> x z.
  by rewrite !real_total_integrand_graph -mulrBr (gaussian_modulation_transform x).1.
split.
- apply: (measure_integral_graph_equivalent _ hRe)=> x z.
  rewrite !real_total_integrand_graph.
  have eq : gc x*(TF f x).1-gs x*(TF f x).2 =
      H x*((TF f x).1*cos t x-(TF f x).2*sin t x) by ring.
  by rewrite eq.
rewrite -e0.
apply: (measure_integral_graph_equivalent _ hIm)=> x z.
rewrite !real_total_integrand_graph.
have eq : gc x*(TF f x).2+gs x*(TF f x).1 =
    H x*((TF f x).2*cos t x+(TF f x).1*sin t x) by ring.
by rewrite eq.
Qed.
End GaussianExchange.
