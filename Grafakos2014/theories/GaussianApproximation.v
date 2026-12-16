(** Grafakos (2014), Theorem 1.2.19 as used in (2.2.15), p. 112.
    Convolution with the rescaled Gaussian converges at each
    point of a bounded continuous field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype normed_module realfun ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanCoordinateTopology EuclideanPositiveAffineIntegral EuclideanAdditiveGroup
  RealMetricBackground MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  BorelRegularMeasureUP BorelFunctionBasic BorelFiniteRealProduct SobolevTaylorMeasurability
  PartialFunctionUP PartialExtendedOrderLoci PartialAbsolutePartsGraph PartialDominatedConvergence
  MeasureBoundedConvergence ExtendedRealOrderLimit RealErrorOrderLimit.
From Grafakos2014 Require Import GaussianKernel.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianApproximation.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation G := (@grafakos_gaussian R n).
Local Notation K := (@grafakos_gaussian_approximate_kernel R n).
Local Notation J f := (real_total_integrand f).
Local Notation Int f a := (is_measure_integral Leb (J f) a%:E).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) a%:E).
Variable f : T -> M.
Hypothesis hF : continuous f.
Variable B : R.
Hypothesis hB : forall x, `|f x| <= B.
Variable c : T.
Variable r : nat -> R.
Hypotheses (hr : forall j, 0 < r j) (hLim : Lim r 0).
Local Notation z j x := (c+r j*:x).
Local Definition A (j : nat) (x : T) := G x*f (z j x).
Local Definition V (x : T) := G x*f c.
Local Definition H (x : T) := B*G x.

Local Lemma dilated_translate_continuous j :
  continuous (fun x : T => (z j x : T)).
Proof.
have hx : continuous (fun x : T => (r j*:x : T)).
  apply: euclidean_map_continuous=> i.
  have e : (fun x : T => ((r j*:x) i : M)) =
      (fun x : T => (r j*x i : M)) by apply: funext=> x; rewrite ffunE.
  rewrite e=> x.
  apply: (@continuousM R [the topologicalType of T] (fun _ => r j) _ x); first exact: cst_continuous.
  exact: (@euclidean_coordinate_continuous R n i x).
move=> x; exact: (continuous_comp (@hx x) (@euclidean_translation_continuous R n c (r j*:x))).
Qed.

Local Lemma gaussian_rescaled_pairing_pointwise x :
  Lim (fun j => A j x) (V x).
Proof.
apply: real_error_extended_order_limit=> eps he.
have hG := @grafakos_gaussian_positive R n x.
have he' : 0 < eps/G x by rewrite divr_gt0.
have hBall : nbhs (f c) [set y : M | mdist (f c) y < eps/G x].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (f c) _)).
  by exists (eps/G x).
have [d hd hD] := (proj1 (metricType_numDomainType.nbhs_mdistP c _)) (@hF c _ hBall).
have hN := inner_norm_nonnegative hX x.
have hDen : 0 < NX x+1 := ltr_wpDl hN (@ltr01 R).
have hSmall : (0 < d/(NX x+1))%R := divr_gt0 hd hDen.
have [k hk] := hLim.2 (d/(NX x+1))%:E hSmall.
exists k=> j hj.
have hDist : mdist c (z j x) < d.
  rewrite inner_metric_distanceE opprD addrA subrr add0r inner_normN inner_normZ (ger0_norm (ltW (hr j))).
  have h := hk j hj.
  rewrite lte_fin ltr_pdivlMr // in h.
  apply: le_lt_trans _ h; apply: (@ler_wpM2l R (r j) (ltW (hr j))).
  by rewrite lerDl.
have hVal := hD _ hDist.
change (is_true (mdist (f c) (f (z j x)) < eps/G x)) in hVal.
rewrite real_line_metric_distanceE in hVal.
rewrite /A /V -mulrBr normrM (ger0_norm (ltW hG)) mulrC -ltr_pdivlMr //.
by rewrite -opprB normrN.
Qed.

Theorem grafakos_1_2_19_gaussian_approximation :
  exists a : nat -> R,
    (forall j, Int (fun x : T => f x*K (r j) c x) (a j)) /\
    Lim a (f c).
Proof.
have hGK := @grafakos_gaussian_unit_integral R n.
have hGB := continuous_borel_function (@grafakos_gaussian_continuous R n).
have hAux t : continuous (t : T -> M) -> is_measure_measurable_function Leb (J (fun x => G x*t x)).
  move=> ht.
  apply: (@sobolev_borel_scalar_integrand_measurable R T Leb hLeb
    (borel_regular_borel_measurable hLeb (@euclidean_lebesgue_borel_regular R n))).
  exact: (@borel_finite_real_product R T _ _ hGB (continuous_borel_function ht)).
have hGa j := hAux _ (fun x => continuous_comp (@dilated_translate_continuous j x) (@hF (z j x))).
have hGc := hAux (fun _ => f c) (@cst_continuous T M (f c)).
have hH := @real_total_integral_scale R T Leb hLeb G 1 B hGK.
have hsH : is_measure_summable Leb (J (fun x : T => H x)) by exists (B*1).
have hDom j : measure_almost_everywhere Leb
    (partial_extended_le_locus (partial_extended_function_absolute_value (J (A j))) (J (fun x : T => H x))).
  apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> x _.
  exists (`|A j x|)%:E,(H x)%:E; split.
  - exists (A j x)%:E; split; first by rewrite real_total_integrand_graph.
    exact: abse_EFin.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin /A /H normrM (ger0_norm (ltW (@grafakos_gaussian_positive R n x))) [B*G x]mulrC.
  exact: (@ler_wpM2l R (G x) (ltW (@grafakos_gaussian_positive R n x)) _ _ (hB _)).
have hPoint : measure_almost_everywhere Leb
    (partial_extended_convergence_locus (fun j => J (A j)) (J V)).
  apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> x _.
  exists (fun j => (A j x)%:E),(V x)%:E.
  split; first by move=> j; rewrite real_total_integrand_graph.
  by split; [rewrite real_total_integrand_graph | exact: gaussian_rescaled_pairing_pointwise].
have [a [e [b [ha [hb [_ [_ hAB]]]]]]] := @measure_bounded_convergence R T Leb hLeb
  (fun j => J (A j)) (J V) (J (fun x : T => H x)) hsH hGa hGc hDom hPoint.
have hi := @real_total_integral_scale R T Leb hLeb G 1 (f c) hGK.
have hV : Int V (f c).
  rewrite mulr1 in hi.
  have eV : (fun x : T => f c*G x) = V by apply: funext=> x; rewrite /V mulrC.
  by rewrite eV in hi.
have eB := EFin_inj (measure_integral_unique hb hV).
exists a; split; last by rewrite eB in hAB.
move=> j.
have h := @euclidean_positive_affine_integral R n c (r j) _ _ (hr j) (ha j).
have hI := @real_total_integral_scale R T Leb hLeb _ _ (((r j)^+n)^-1) h.
have e1 : (r j)^+n != 0 by rewrite gt_eqF ?exprn_gt0.
rewrite mulrA (mulVf e1) mul1r in hI.
have eScaled : (fun x : T => ((r j)^+n)^-1*A j ((r j)^-1*:(x-c))) =
    fun x => f x*K (r j) c x.
  apply: funext=> x.
  have eShift : z j ((r j)^-1*:(x-c)) = x.
    by rewrite scalerA divff ?gt_eqF // scale1r addrCA subrr addr0.
  rewrite /A eShift /grafakos_gaussian_approximate_kernel; ring.
by rewrite eScaled in hI.
Qed.
End GaussianApproximation.
