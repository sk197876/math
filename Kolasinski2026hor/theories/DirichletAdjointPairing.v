(** MK2, Lemma 6.11, p. 19. Pass both mixed energies to the
    limit and estimate the pairing of the bounded load with
    the original zero-trace field by the negative norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP Distributions CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP RestrictedIntegralIdentity
  TotalScalarLpUP TotalScalarLpFiniteSeminorm ExtendedRealOrderLimit.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators AdjointVariableTestLimit.
From MK2 Require Import DirichletLoneTests DirichletSignedWeakEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAdjointPairing.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation valD := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation D phi := (@current_map_differential R m k U phi).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Neg := (@mk2_6_6_negative_norm R m k U hU 0 +oo).
Local Notation Lim seq a := (extended_order_limit (fun i => (seq i)%:E) a%:E).

Theorem mk2_6_11_lone_adjoint_pairing (a : X -> A) K (u theta : X -> Y) (F G : X -> H)
    (S : DD) b C M s0 (phi : nat -> X -> Y) (B : nat -> R) :
  @mk2_6_16_vector_w1p_zero_trace R m k U hU 1 u F ->
  @mk2_6_2_T_action R m k U hU setT a F S -> (Neg S <= C%:E)%E ->
  0 <= K -> 0 <= M -> 0 <= b ->
  measure_almost_everywhere mu [set x | (op (a x) <= K%:E)%E] ->
  measure_almost_everywhere mu [set x | NY (theta x) <= b] ->
  measure_almost_everywhere mu [set x | NH (G x) <= M] ->
  I (fun x => dot (theta x) (u x)) s0 ->
  (forall zeta, is_elliptic_system_test U zeta -> exists q : R,
    I (fun x => dot (theta x) (zeta x)) q /\ is_elliptic_energy U a G (D zeta) (-q)) ->
  (forall n, is_elliptic_system_test U (phi n)) ->
  (forall n, 0 <= B n <= M+1) -> Lim B M ->
  (forall n x, U x -> NH (D (phi n) x) <= B n) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => elliptic_form_value (a x) (G x) (F x))) ->
  measure_almost_everywhere mu [set x | Lim (fun n => elliptic_form_value (a x) (D (phi n) x) (F x))
    (elliptic_form_value (a x) (G x) (F x))] ->
  `|s0| <= C*M.
Proof.
move=> hu hAct hNeg hK hM hb hA ht hG hPair hWeak hPhi hB hLim hGrad hMeas hConv.
have [test hTest] := choice (fun zeta : {f : X -> Y | is_elliptic_system_test U f} =>
  @mk2_6_11_realize_elliptic_system_test R m k U hU (proj1_sig zeta) (proj2_sig zeta)).
pose chosen zeta : DT := if pselect (is_elliptic_system_test U zeta) is left h then test (exist _ zeta h) else 0.
have eTest zeta : is_elliptic_system_test U zeta -> tv (chosen zeta)=zeta.
  rewrite /chosen; case: pselect=> [h|h].
  - by move=> _; exact: (hTest (exist _ zeta h)).
  by move=> h0; exfalso; exact: h h0.
pose F0 zeta := valD S (chosen zeta).
have hEq zeta : is_elliptic_system_test U zeta -> is_elliptic_energy U a (D zeta) F (-F0 zeta).
  move=> hz; have h := hAct (chosen zeta).
  by rewrite setTI (eTest zeta hz) in h.
have hEGrad i : measure_almost_everywhere mu [set x | NH (D (phi i) x) <= B i].
  apply: (@measure_almost_everywhere_mono R E mu hm U _ _ (@measure_restrict_almost_everywhere_set R E Leb hLeb U)).
  by move=> x hx; exact: hGrad i x hx.
have hTestBound i : `|F0 (phi i)| <= C*B i.
  apply: (@mk2_6_11_adjoint_uniform_test_bound R m k U hU S C (chosen (phi i)) (B i) hNeg (andP (hB i)).1)=> x hx.
  by rewrite (eTest _ (hPhi i)); exact: hGrad i x hx.
have hFL := hu.1.2.2.2.1.
pose d := finite_total_scalar_lp_norm mu 1%:E (fun x => NH (F x)).
have hD := @mk2_6_11_nonnegative_lone_integral R m U _ hFL (fun x => inner_norm_nonnegative hH _).
have [v [hv hV]] := @mk2_6_11_variable_adjoint_test_limit R m k U a K F G F0 phi d (M+1) C M B
  hUM hK hA hEq hPhi hD hB hEGrad hTestBound hLim hMeas hConv.
have e := @mk2_6_11_variable_reverse_adjoint_test_limit R m k U hUM a K M b s0 v theta u F G
  hM hb hK hA ht hG hPair hv hWeak (@mk2_6_11_lone_compact_test_approximation R m k U hU u F hu).
by move: hV; rewrite e normrN.
Qed.
End DirichletAdjointPairing.
