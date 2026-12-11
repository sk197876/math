(** Giusti (2003), section 8.5 and Theorem 10.3. Integrate the
    bounds for products and coordinate sums on a chart patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralComparison
  MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  TotalScalarLpUP TotalScalarLpFiniteSeminorm MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic PartialExtendedOrderLoci RadialHolderExtensionPolar
  EllipticFiniteTestIntegrals FiniteSumCauchy.
From Giusti2003 Require Import BoundaryTangentialGradientMoment.
From Giusti2003 Require Import BoundaryScalarPairingMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryRestrictedSquareMajorant.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set X.
Local Notation nu := (measure_restrict mu U).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation L := (total_scalar_lp nu (2:R)%:E).
Local Notation I g a := (is_measure_integral nu (real_total_integrand g) a%:E).

Lemma giusti_10_3_square_moment_from_majorant (f F : X -> R) b :
  L f -> I F b -> (forall x, U x -> (f x)^+2 <= F x) ->
  exists a, I (fun x => (f x)^+2) a /\ 0 <= a <= b.
Proof.
move=> hf hF hDom.
pose S x := (f x)^+2.
have hM := @giusti_10_3_square_of_measurable R X nu hn f hf.2.1.
have hLe : measure_almost_everywhere nu
    (partial_extended_le_locus (real_total_integrand S) (real_total_integrand F)).
  apply: (@measure_almost_everywhere_mono R X nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R X mu hm U))=> x hx.
  exists (S x)%:E, (F x)%:E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin; exact: hDom x hx.
have [a [c [ha [hc hAC]]]] := @measurable_integral_comparison R X nu hn _ _
  hM hF.1 hLe (or_introl (ex_intro _ _ (conj hF (ltry _)))).
rewrite (measure_integral_unique hc hF) in hAC.
have ha0 := @total_integral_nonnegative R X nu S a hn (fun x => sqr_ge0 (f x)) ha.
have hFin : a \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hAC (ltry _).
exists (fine a); rewrite fineK //.
split=> //; apply/andP; by split; rewrite -lee_fin fineK.
Qed.

Theorem giusti_10_3_product_derivative_square (a b u w : X -> R) B C s t :
  0 <= B -> 0 <= C ->
  (forall x, U x -> Num.norm (a x) <= B /\ Num.norm (b x) <= C) ->
  L (fun x => a x*w x+b x*u x) ->
  I (fun x => (w x)^+2) s -> I (fun x => (u x)^+2) t ->
  exists q, I (fun x => (a x*w x+b x*u x)^+2) q /\
    0 <= q <= 2*(B^+2*s+C^+2*t).
Proof.
move=> hB hC hBd hLp hs ht.
have hs' := @real_total_integral_scale R X nu hn _ s (B^+2) hs.
have ht' := @real_total_integral_scale R X nu hn _ t (C^+2) ht.
have hSum := @real_total_integral_scale R X nu hn _ _ 2
  (@real_total_integral_add R X nu hn _ _ _ _ hs' ht').
apply: (@giusti_10_3_square_moment_from_majorant _ _ _ hLp hSum)=> x hx.
have [ha hb] := @hBd x hx.
have hSq (k c z : R) : 0 <= c -> Num.norm k <= c -> (k*z)^+2 <= c^+2*z^+2.
  move=> hc hkc.
  have hK : k^+2 <= c^+2.
    by rewrite -[k^+2](ger0_norm (sqr_ge0 k)) normrX (ler_sqr (normr_ge0 _) hc).
  rewrite exprMn.
  exact: (@ler_wpM2r R (z^+2) (sqr_ge0 z) _ _ hK).
have hA := hSq (a x) B (w x) hB ha.
have hT := hSq (b x) C (u x) hC hb.
have h0 : 0 <= (a x*w x-b x*u x)^+2 := sqr_ge0 _.
nra.
Qed.

Theorem giusti_10_3_weak_sum_square_moment (J : finType) (g : J -> X -> R) (a : J -> R) :
  L (fun x => \sum_j g j x) ->
  (forall j, I (fun x => (g j x)^+2) (a j)) ->
  exists b, I (fun x => (\sum_j g j x)^+2) b /\
    0 <= b <= (#|J|%:R)*(\sum_j a j).
Proof.
move=> hg hG.
have hS := @elliptic_finite_test_integrals_sum R X nu hn J _ a hG.
have hR := @real_total_integral_scale R X nu hn _ _ (#|J|%:R) hS.
apply: (@giusti_10_3_square_moment_from_majorant _ _ _ hg hR)=> x _.
have h := @finite_sum_cauchy_squared R J predT (fun j => g j x).
by rewrite cardT in h *; exact: h.
Qed.
End BoundaryRestrictedSquareMajorant.
