(** Gilbarg and Trudinger (2001), §7.3, pp. 149–150, equation (7.16)
    and Theorem 7.4. The signed integral identity on smooth compactly
    supported scalar tests is preserved by local L1 limits. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions InnerMetric InnerNorm RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP FiniteCoordinates
  SymmetricMultiIndices SymmetricMonomialTuples Distributions
  DistributionIteratedDerivative DistributionMultiindexDerivative
  EllipticDistributionLimitUP MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasurableFunctionUP MeasurableTotalRealAddition RealMetricBackground PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  SmoothCompactSet SmoothTestEvaluation SmoothFunctionSupport NormRegularity
  NormOpenDomainLaws NormCompactFunctionBound TestZeroExtensionSealed
  EllipticLocalConvolutionTests EuclideanDistributionMeasureContext TopologicalBorel
  SmoothCompactTestMeasurable RestrictedIntegralIdentity RestrictedFunctionMeasurability
  SummableRealNormed TotalScalarPairing TotalScalarLpUP PartialScalarProduct
  MeasurableGraphEquivalence VectorDaniellPairingMeasurability
  RealErrorOrderLimit ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  RealScalarOrderLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDerivative.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o _ _ GX GS U hU).
Local Notation DD := (@distribution_space R X R^o _ _ GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o _ _ GX GS U hU).
Local Notation dd := (@distribution_value R X R^o _ _ GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o _ _ GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o _ _ GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o _ _ GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o _ _ GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o _ _ GX GS U hU).
Local Notation ex := (@coordinate_basis R n).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o _ _ GX GS
  U hU E ev hE D hD).
Local Notation mu := (measure_restrict Leb (U : set T)).

(** Source for [locally_integrable]: the local integrability in
    §7.3, p. 149. Outside the open domain the chosen total
    representative has no effect on any test or integrability condition. *)
Definition locally_integrable (u : X -> R) :=
  is_measure_measurable_function mu (partial_function_total (u : T -> real_line_metric R)) /\
  forall K : set XT, compact K -> K `<=` U ->
    summable_real_functions (measure_restrict Leb (K : set T)) u.

(** Source for [has_weak_derivative]: Gilbarg and Trudinger (7.16),
    p. 149. The natural number i is the length |alpha|. The sign
    multiplies the integral against the derivative of the test. *)
Definition has_weak_derivative i (alpha : symmetric_indices n i) (u v : X -> R) :=
  [ /\ locally_integrable u, locally_integrable v &
  forall phi : DT, exists a : R,
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun x => u x * test (Q (symmetric_monomial_tuple ex alpha) phi) x)) a%:E /\
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun x => v x * test phi x)) (((-1)^+i * a)%R)%:E ].

(** Source for [weak_derivative_distribution]: equation (7.16)
    expressed using the derivative of a distribution from Federer
    4.1.1. A distribution represented by u has weak derivative v
    exactly when its differentiated distribution is represented by v. *)
Theorem weak_derivative_distribution i (alpha : symmetric_indices n i)
    (u v : X -> R) (F : DD) :
  locally_integrable u -> locally_integrable v ->
  @is_elliptic_scalar_distribution_density R n U hU F u ->
  (has_weak_derivative alpha u v <->
    @is_elliptic_scalar_distribution_density R n U hU
      (@distribution_multiindex_derivative R X R^o _ _ GX GS U hU E ev hE D hD
        n ex i alpha F) v).
Proof.
move=> hu hv hF.
have hEval phi := @distribution_multiindex_derivative_evaluation R X R^o
  _ _ GX GS U hU E ev hE D hD n ex i alpha F phi.
split.
- move=> [_ _ hWeak] phi.
  have [a [ha hb]] := hWeak phi.
  have e := measure_integral_unique ha (hF (Q (symmetric_monomial_tuple ex alpha) phi)).
  have ea := EFin_inj e.
  rewrite hEval /= -ea.
  exact: hb.
- move=> hDer; split=> // phi.
  exists (dd F (Q (symmetric_monomial_tuple ex alpha) phi)); split.
  - exact: hF.
  have h := hDer phi.
  by rewrite hEval in h.
Qed.

(** Source for [locally_integrable_add]: local integrability in
    §7.3 is preserved by addition, as used in the linearity of
    the Sobolev spaces in §7.5. *)
Lemma locally_integrable_add (u v : X -> R) :
  locally_integrable u -> locally_integrable v ->
  locally_integrable (fun x => u x + v x).
Proof.
move=> [hu huK] [hv hvK]; split.
- exact: (measurable_total_real_add (measure_restrict_is_measure hLeb U) hu hv).
- move=> K hK hKU.
  exact: (summable_real_add (measure_restrict_is_measure hLeb K)
    (huK K hK hKU) (hvK K hK hKU)).
Qed.

(** Source for [test_integral_add]: the sum of the two test
    integrals on the domain in (7.16). Extend the integrands by
    zero and use additivity of Lebesgue integration. *)
Local Lemma test_integral_add (u v : T -> R) (a b : R) :
  is_measure_subset_integral Leb (U : set T) (real_total_integrand u) a%:E ->
  is_measure_subset_integral Leb (U : set T) (real_total_integrand v) b%:E ->
  is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun x => u x+v x)) (a+b)%:E.
Proof.
move=> hu hv.
pose cut (g : T -> R) x := if pselect (U x) then g x else 0.
have hOn g x : U x -> cut g x = g x by rewrite /cut; case: pselect.
have hOff g x : ~ U x -> cut g x = 0 by rewrite /cut; case: pselect.
have hu' := (@real_subset_integral_total R T Leb U u (cut u) a%:E (hOn u) (hOff u)).1 hu.
have hv' := (@real_subset_integral_total R T Leb U v (cut v) b%:E (hOn v) (hOff v)).1 hv.
have hSum := real_total_integral_add hLeb hu' hv'.
apply: (@real_subset_integral_total R T Leb U _ _ _ _ _).2 hSum.
- by move=> x hx; rewrite !hOn.
- by move=> x hx; rewrite !hOff // add0r.
Qed.

(** Source for [weak_derivative_add]: linearity of weak
    differentiation in §7.3, p. 150, directly from (7.16). *)
Lemma weak_derivative_add i (alpha : symmetric_indices n i) (u v g j : X -> R) :
  has_weak_derivative alpha u g -> has_weak_derivative alpha v j ->
  has_weak_derivative alpha (fun x => u x + v x) (fun x => g x + j x).
Proof.
move=> [hu hg hUweak] [hv hj hVweak].
split; [exact: locally_integrable_add | exact: locally_integrable_add |].
move=> phi.
have [a [ha hga]] := hUweak phi.
have [b [hb hjb]] := hVweak phi.
have hDsum := test_integral_add ha hb.
have hSum := test_integral_add hga hjb.
exists (a+b); split.
- have e : (fun x : T => (u x + v x) * test (Q (symmetric_monomial_tuple ex alpha) phi) x) =
    (fun x : T => u x * test (Q (symmetric_monomial_tuple ex alpha) phi) x +
                  v x * test (Q (symmetric_monomial_tuple ex alpha) phi) x).
    by apply: funext => x; rewrite mulrDl.
  by rewrite e.
- have e : (fun x : T => (g x + j x) * test phi x) =
    (fun x : T => g x * test phi x + j x * test phi x).
    by apply: funext => x; rewrite mulrDl.
  by rewrite e mulrDr.
Qed.

(** Source for [locally_lone_converges]: the convergence in
    Theorem 7.4, p. 150, tested on each compact subset of U. *)
Definition locally_lone_converges (u : nat -> X -> R) (v : X -> R) :=
  forall K : set XT, compact K -> K `<=` U ->
  exists d : nat -> R,
    (forall j, is_measure_subset_integral Leb (K : set T)
      (real_total_integrand (fun x => `|u j x-v x|)) (d j)%:E) /\
    extended_order_limit (fun j => (d j)%:E) 0.

(** Source for [gt_7_4_local_lone_test_limit]: pass from local
    L1 convergence to the integrals in (7.16), as in the
    implication from strong to weak derivatives in Theorem 7.4. *)
Local Lemma gt_7_4_local_lone_test_limit (u : nat -> X -> R) (v : X -> R)
    (phi : DT) (a : nat -> R) :
  locally_integrable v -> locally_lone_converges u v ->
  (forall j, is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun x => u j x*test phi x)) (a j)%:E) ->
  exists b : R, is_measure_subset_integral Leb (U : set T)
    (real_total_integrand (fun x => v x*test phi x)) b%:E /\
    extended_order_limit (fun j => (a j)%:E) b%:E.
Proof.
move=> [_ hV] hConverges hActions.
have [KC hSupport] := smooth_test_support_bound hE phi.
pose K := smooth_compact_carrier KC.
have hK : compact (K : set XT) := smooth_compact_is_compact KC.
have hKU : K `<=` U := smooth_compact_in_domain KC.
have hOff x : ~ K x -> test phi x = 0.
  case: (pselect (test phi x = 0))=> // hNotZero hx; exfalso; apply: hx.
  apply: hSupport; split.
  - case: (pselect (U x))=> // hn; exfalso; apply: hNotZero.
    exact: (smooth_test_value_outside hE phi hn).
  - exact: (@subset_closure XT _ x hNotZero).
have hKmeas := @euclidean_distribution_measure_borel R n K
  (closed_borel_set (compact_closed (@metric_hausdorff R XT) hK)).
pose nu := measure_restrict Leb (K : set T).
have hNu := measure_restrict_is_measure hLeb K.
pose hFull := fun x (_ : True) => @norm_full_domain_interior R X NX x.
pose ef := @distribution_smooth_space R X R^o NX (fun s : R^o => `|s|) GX GS setT hFull.
pose evf := @distribution_smooth_value R X R^o NX (fun s : R^o => `|s|) GX GS setT hFull.
pose hEf := @distribution_smooth_laws R X R^o NX (fun s : R^o => `|s|) GX GS setT hFull.
pose J := @TestZeroExtension.operator R X R^o NX (fun s : R^o => `|s|) GX GS
  U setT hFull (fun _ _ => Logic.I) E ef ev evf hE hEf.
have hPhi := @smooth_test_value_measurable R X R^o NX (fun s : R^o => `|s|)
  GX GS Leb hLeb (@euclidean_distribution_measure_open R n) ef evf hEf (J phi).
have eTest := @elliptic_test_extension_value R n U hU phi.
change (smooth_test_value hEf (J phi) = test phi) in eTest.
rewrite eTest in hPhi.
have hPhiK := @measurable_function_for_restricted_measure R T
  (real_norm_metric_space GS) Leb hLeb K _ hPhi.
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X R^o NX
  (fun s : R^o => `|s|) GX GS U K (test phi) hK hKU
  (norm_class_continuous (smooth_test_value_smooth hE phi 0%N)).
have hBoundAll x : `|test phi x| <= M.
  by case: (pselect (K x))=> hx; [exact: hBound | rewrite hOff // normr0 ltW].
pose pair (w : X -> R) := real_total_integrand (fun x => w x*test phi x).
have hMove w b : is_measure_subset_integral Leb (U : set T) (pair w) b <->
    is_measure_integral nu (pair w) b.
  have hZero x : ~ K x -> w x*test phi x = 0 by move=> hx; rewrite hOff // mulr0.
  have hZeroU x : ~ U x -> w x*test phi x = 0 by move=> hx; apply: hZero=> hxK; exact: hx (hKU x hxK).
  rewrite (@real_subset_integral_total R T Leb U _ _ b (fun _ _ => erefl _) hZeroU).
  rewrite (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKmeas).
  symmetry; exact: (@real_subset_integral_total R T Leb K _ _ b (fun _ _ => erefl _) hZero).
have hDom w x : `|w x*test phi x| <= M * `|w x|.
  rewrite normrM (mulrC M); exact: (ler_wpM2l (normr_ge0 _) (hBoundAll x)).
have hVS := hV K hK hKU.
have [dV hdV] := summable_real_absolute hNu hVS.
have [cV hcV] := hVS.
have hVMeas := @real_integrand_measurable_scalar_norm R T nu hNu v hcV.1.
have hProd := @measurable_scalar_product R T nu hNu _ _ hVMeas hPhiK.
have hVP : is_measure_measurable_function nu (pair v).
  exact: (measurable_function_graph_equivalent (total_scalar_product_integrand_graph v (test phi)) hProd).
have [b [hb _]] := real_total_dominated_integral hNu hVP
  (@real_total_integral_scale R T nu hNu _ dV M hdV) (hDom v).
exists b; split; first exact: (hMove v b%:E).2 hb.
have [errors [hErrors hErrorLimit]] := hConverges K hK hKU.
have hDelta j : `|a j-b| <= M*errors j.
  have hu := (hMove (u j) (a j)%:E).1 (hActions j).
  have hSub := real_total_integral_subtract hNu hu hb.
  have e : (fun x => u j x*test phi x-v x*test phi x) =
      (fun x => (u j x-v x)*test phi x) by apply: funext=> x; rewrite mulrBl.
  rewrite e in hSub.
  have hErr := (@restricted_integral_zero_extension_iff R T Leb hLeb K _ _ hKmeas).2 (hErrors j).
  have hBig := @real_total_integral_scale R T nu hNu _ (errors j) M hErr.
  have [d [hd hB]] := real_total_dominated_integral hNu hSub.1 hBig
    (hDom (fun x => u j x-v x)).
  by rewrite (EFin_inj (measure_integral_unique hSub hd)).
apply: real_integral_error_comparison_limit hDelta _.
by move: (real_scalar_order_limit M hErrorLimit); rewrite mulr0.
Qed.

(** Source for [gt_7_4_weak_derivative_of_local_lone_limit]:
    Theorem 7.4, p. 150, the strong-to-weak implication.
    Local L1 limits preserve the signed test identity (7.16). *)
Theorem gt_7_4_weak_derivative_of_local_lone_limit i (alpha : symmetric_indices n i)
    (u v : X -> R) (f g : nat -> X -> R) :
  locally_integrable u -> locally_integrable v ->
  locally_lone_converges f u -> locally_lone_converges g v ->
  (forall j, has_weak_derivative alpha (f j) (g j)) ->
  has_weak_derivative alpha u v.
Proof.
move=> hu hv hf hg hDer; split=> // phi.
pose psi := Q (symmetric_monomial_tuple ex alpha) phi.
have hTest j : exists c : R,
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun x => f j x*test psi x)) c%:E /\
    is_measure_subset_integral Leb (U : set T)
      (real_total_integrand (fun x => g j x*test phi x)) (((-1)^+i*c)%R)%:E.
  by have [_ _ h] := hDer j; exact: h.
pose a j := proj1_sig (cid (hTest j)).
have ha j := proj2_sig (cid (hTest j)).
have [b [hb hLim]] := gt_7_4_local_lone_test_limit hu hf (fun j => (ha j).1).
have [d [hd hDLim]] := gt_7_4_local_lone_test_limit hv hg (fun j => (ha j).2).
have he := EFin_inj (extended_order_limit_unique hDLim
  (real_scalar_order_limit ((-1)^+i) hLim)).
exists b; split=> //.
by rewrite -he.
Qed.

End WeakDerivative.
