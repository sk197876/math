(** Giusti (2003), §10.4, pp. 369–370, (10.61)–(10.62).
    Test the quadratic Dirichlet equation with the zero-trace
    solution by passing the gradient and volume pairings to the
    limit. Apply coercivity and the zero-trace Poincaré inequality. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric InnerProductUP
  InnerNorm InnerMetric HilbertFormCompactness LinearBasis
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticPartialEnergy
  PartialFunctionBasic MeasurableFunctionUP MeasureUP MeasureIntegralUP MeasureLpNormUP MeasureLpNorm
  SummableRealFunctionUP ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RealScalarOrderLimits.
From Giusti2003 Require Import BoundaryEnergyPassage ConstantCoefficientCoercivity.
From Giusti2003 Require Import DirichletVolumeLoadPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletVolumeEnergy.
Variables (R : realType) (X : choiceType) (Y H : lmodType R).
Variable dot : Y -> Y -> R.
Hypothesis hDot : is_inner_product dot.
Variable B : H -> H -> R.
Hypothesis hB : is_inner_product B.
Variable k : nat.
Variable basis : 'I_k -> Y.
Hypothesis hBasis : is_basis basis.
Local Notation NY := (inner_norm hDot).
Local Notation YT := (inner_metric_space hDot).
Local Notation NH := (inner_norm hB).
Local Notation GH := (inner_norm_real_norm hB).
Local Notation HT := (inner_metric_space hB).
Local Notation HN := (real_norm_metric_space GH).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable A : S_m H R^o 2.
Local Notation a := (fun _ : X => A).
Local Notation I f z := (is_measure_integral mu (real_total_integrand f) z%:E).
Local Notation YF f := (partial_function_total (f : X -> YT)).
Local Notation HF f := (partial_function_total (f : X -> HT)).
Local Notation HFN f := (partial_function_total (f : X -> HN)).
Local Notation MY f := (is_measure_measurable_function mu (YF f)).
Local Notation MH f := (is_measure_measurable_function mu (HF f)).
Local Notation MHN f := (is_measure_measurable_function mu (HFN f)).
Local Notation L z b := (extended_order_limit (fun j => (z j)%:E) (b%:E)).
Local Notation energy f g := (fun x => elliptic_form_value A (f x) (g x)).
Local Notation E f g := (elliptic_partial_energy_integrand a (HFN f) (HFN g)).
Local Notation pair g u := (fun x => dot (g x) (u x)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).

Theorem giusti_10_62_volume_energy_bound (u g : X -> Y) (Du : X -> H)
    (u_j : nat -> X -> Y) (Du_j : nat -> X -> H)
    (c M rho s ug gg : R) (err errD : nat -> R) :
  0 < c -> 0 < M -> 0 <= rho -> 0 <= s ->
  (symmetric_operator_norm GH.1 (fun t : R^o => (`|t|)%R) A <= M%:E)%E ->
  MHN Du -> is_measure_measurable_function mu (E Du Du) ->
  measure_lp_norm mu NH 2 (HFN Du) = s%:E ->
  MY g -> MY u -> I (SqY g) gg -> I (SqY u) ug ->
  Num.sqrt ug <= rho*s ->
  (forall z, I (energy Du Du) z -> c*s^+2 <= z) ->
  (forall j, MY (fun x => u_j j x-u x) /\ 0 <= err j /\
    I (SqY (fun x => u_j j x-u x)) (err j)) ->
  L err 0 ->
  (forall j, MH (fun x => Du_j j x-Du x) /\
    is_measure_measurable_function mu (E Du (fun x => Du_j j x-Du x)) /\
    0 <= errD j /\ I (SqH (fun x => Du_j j x-Du x)) (errD j)) ->
  L errD 0 ->
  (forall j, exists z, I (pair g (u_j j)) z /\ I (energy Du (Du_j j)) (-z)) ->
  exists z, I (pair g u) z /\ I (energy Du Du) (-z) /\
    s <= (rho/c)*Num.sqrt gg.
Proof.
move=> hc hM hRho hs hA hDu hEDu hsE hg hu hg2 hu2 hPoincare hCoercive hErr hL hErrD hLD hTest.
have [v hv] := choice hTest.
have [ell [hEll [hBnd hLV]]] := @giusti_10_62_volume_load_passage
  R X Y dot hDot k basis hBasis mu hm g u u_j gg ug err v hg hu hg2 hu2 hErr hL (fun j => (hv j).1).
have [b [hb hLE]] := @giusti_10_3_weak_energy_passage R X H B hB mu hm a M hM
  (fun _ => hA) Du Du Du_j s s errD (fun j => -v j) hDu hDu hEDu hsE hsE
  (fun j => (hErrD j).1) (fun j => (hErrD j).2.1) (fun j => (hErrD j).2.2)
  hLD (fun j => (hv j).2).
have hMinus := @real_scalar_order_limit R v ell (-1) hLV.
have hNeg : L (fun j => -v j) (-ell).
  by move: hMinus; rewrite mulN1r; under eq_fun do rewrite mulN1r.
have eb : b = -ell := EFin_inj (@extended_order_limit_unique R _ _ _ hLE hNeg).
rewrite eb in hb.
exists ell; split=> //; split=> //.
have hForce : 0 <= rho*Num.sqrt gg by rewrite mulr_ge0 ?sqrtr_ge0.
have hBound : -ell <= s*(rho*Num.sqrt gg).
  apply: le_trans (ler_norm (-ell)) _.
  rewrite normrN.
  apply: le_trans hBnd _.
  have e : s*(rho*Num.sqrt gg) = Num.sqrt gg*(rho*s) by ring.
  rewrite e.
  exact: (ler_wpM2l (sqrtr_ge0 _) hPoincare).
have hE := @giusti_10_15_l2_energy_bound R c s (rho*Num.sqrt gg) (-ell)
  hc hs hForce (hCoercive _ hb) hBound.
have eS : c^-1*(rho*Num.sqrt gg) = (rho/c)*Num.sqrt gg by ring.
by rewrite -eS.
Qed.
End DirichletVolumeEnergy.
