(** Menne (2013), Theorem 3.2, p. 722. Recover the sharp norm by
    testing along the pointwise direction of the representing field.
    Retain the measurable Lp coordinates of the representing field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP InnerNorm InnerNormInequalities RealNormUP NormMetric
  OrthonormalFamilies LinearBasis FiniteDualDimension OrthonormalParseval
  MeasureUP MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  RealMetricBackground RealReciprocalBorel MeasurableTotalBasic
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarArithmetic TotalScalarMeasurability LinfinitySequenceEnvelope LpConjugatePair ConjugateExponents
  LpFunctionalDensityUP LpFunctionalDensity FunctionOperatorSeminorm.
From Menne2013 Require Import GradientDensity GradientDensityNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SharpDensity.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable d : nat.
Variable e : 'I_d -> V.
Hypothesis he : orthonormal_family B e.
Hypothesis hBasis : is_basis e.
Local Notation F := (GRing.Lmodule.clone R (X -> V) _).
Local Notation N := (inner_norm hB).
Local Notation coord := (dual_basis hBasis).
Local Notation length g := (fun x => N (g x)).
Variable L : {linear F -> R^o}.
Variables p b : R.
Local Notation q := (finite_conjugate_exponent p).
Local Notation Lp := (total_scalar_lp mu p%:E).
Local Notation Lq := (total_scalar_lp mu q%:E).
Local Notation np := (finite_total_scalar_lp_norm mu p%:E).
Local Notation nq := (total_scalar_lp_norm mu q%:E).

Theorem menne_3_2_gradient_density_sharp_coordinates :
  1 < p -> 0 <= b ->
  (forall f : F, (forall i, Lp (fun x => coord i (f x))) ->
    Lp (length f) -> `|L f| <= b * np (length f)) ->
  exists g : X -> V,
    (forall i, Lq (fun x => coord i (g x))) /\
    Lq (length g) /\ (nq (length g) <= b%:E)%E /\
    forall f : F, (forall i, Lp (fun x => coord i (f x))) ->
      is_measure_integral mu
        (real_total_integrand (fun x => B (f x) (g x))) (L f)%:E.
Proof.
move=> hp hb hL.
have hUnit i : N (e i) = 1.
  apply: (@inner_norm_value R V B hB (e i) 1) ler01 _.
  by rewrite expr1n (orthonormal_diagonal he i).
have hEmbed i f : Lp f -> `|L (fun x => f x *: e i)| <= b * np f.
  move=> hf.
  pose f0 : F := fun x => f x *: e i.
  have heq : length f0 = fun x => `|f x|.
    by apply: funext=> x; rewrite /f0 inner_normZ hUnit mulr1.
  have hAbs := @total_scalar_lp_absolute R X mu hm p%:E f hf.
  have hOn : Lp (length f0) by rewrite heq.
  have hN := @finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hOn hf.
  have hLe : np (length f0) <= np f.
    apply: hN=> x.
    have hx : N (f0 x) = `|f x| := congr1 (fun u : X -> R => u x) heq.
    by rewrite hx normr_id.
  have hEmbedCoord j : Lp (fun x => coord j (f0 x)).
    have hCoordEq : (fun x => coord j (f0 x)) = (fun x => f x * (if i == j then 1 else 0)).
      apply: funext=> x; rewrite /f0 linearZ.
      change (f x * coord j (e i) = f x * (if i == j then 1 else 0)).
      by rewrite dual_basisE.
    rewrite hCoordEq; case: (i == j).
    - have e1 : (fun x => f x * 1) = f by apply: funext=> x; rewrite mulr1.
      by rewrite e1.
    have e0 : (fun x => f x * 0) = (fun _ => 0) by apply: funext=> x; rewrite mulr0.
    have hpe : (1 <= p%:E)%E by rewrite lee_fin; exact: ltW hp.
    by rewrite e0; exact: (@total_scalar_lp_zero R X mu hm p%:E hpe).
  exact: le_trans (hL f0 hEmbedCoord hOn) (@ler_wpM2l R b hb _ _ hLe).
have [g [hCoord hRep]] := @menne_3_2_gradient_density_coordinates R X V mu hm B
  (inner_bilinear hB) [the finType of 'I_d] e he hBasis L p b hp hb hEmbed.
have [_ [hG _]] := @menne_3_2_gradient_density_norm_bound R X V mu hm B hB d e he hBasis q g
  (ltW (finite_conjugate_exponent_strict hp)) (fun i => (hCoord i).1).
pose s (x : X) := (N (g x))^-1.
have hS : @is_measure_measurable_function R X
    [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
    mu (total_scalar_function s).
  have hR : is_measure_measurable_function mu (partial_function_total
      (s : X -> real_line_metric R)).
    exact (@measurable_total_borel_postcomposition R X
      [the topologicalType of real_line_metric R] [the topologicalType of real_line_metric R]
      mu hm (length g) (fun t => t^-1) (@total_scalar_real_measurable R X mu hm (length g) hG.2.1)
      (@real_reciprocal_borel R)).
  exact (@real_total_scalar_measurable R X mu hm s hR).
pose test (f : X -> R) : F := fun x => (f x * s x) *: g x.
pose A (f : X -> R) := L (test f).
have hCoeff i x : `|coord i (g x)| <= N (g x).
  rewrite (@orthonormal_basis_inner_coordinate R V B hB [the finType of 'I_d] e he hBasis).
  by move: (@inner_cauchy R V B hB (g x) (e i)); rewrite hUnit mulr1.
have hScale f x : `|f x * s x| * N (g x) <= `|f x|.
  have hs0 : 0 <= s x by rewrite /s invr_ge0 inner_norm_nonnegative.
  rewrite normrM (ger0_norm hs0) /s -mulrA.
  case: (eqVneq (N (g x)) 0)=> [->|hnz].
  - by rewrite invr0 mulr0 mulr0 normr_ge0.
  - by rewrite mulVf // mulr1.
have hTestCoeff f : Lp f -> forall i, Lp (fun x => coord i (test f x)).
  move=> hf i.
  have hFs := @measurable_total_scalar_product R X mu hm f s hf.2.1 hS.
  have hFc := @measurable_total_scalar_product R X mu hm (fun x => f x*s x)
    (fun x => coord i (g x)) hFs (hCoord i).1.2.1.
  have hVal : (fun x => coord i (test f x)) = (fun x => f x*s x*coord i (g x)).
    by apply: funext=> x; rewrite /test linearZ.
  apply: (@total_scalar_lp_domination R X mu hm p%:E f _ hf); first by rewrite hVal.
  move=> x.
  have hx : coord i (test f x) = f x*s x*coord i (g x) := congr1 (fun u : X -> R => u x) hVal.
  rewrite hx normrM.
  exact: le_trans (@ler_wpM2l R _ (normr_ge0 _) _ _ (hCoeff i x)) (hScale f x).
have hPair f x : B (test f x) (g x) = f x * N (g x).
  rewrite /test (bilZl (inner_bilinear hB)) -inner_norm_sqr expr2.
  change ((f x * s x) * (N (g x) * N (g x)) = f x * N (g x)).
  rewrite /s -mulrA [((N (g x))^-1 * (N (g x) * N (g x)))]mulrA.
  case: (eqVneq (N (g x)) 0)=> [->|hn].
  - by rewrite invr0 !mulr0.
  - by rewrite mulVf // mul1r.
have hDense : is_lp_functional_density mu p%:E q%:E A (length g).
  split=> // f hf.
  have hRepF := hRep (test f) (hTestCoeff f hf).
  have hEq : (fun x => B (test f x) (g x)) = (fun x => f x * N (g x)).
    by apply: funext=> x; exact: hPair.
  by rewrite -hEq.
have hA f : Lp f -> `|A f| <= b * np f.
  move=> hf.
  have hTestL := @menne_3_2_gradient_density_norm_bound R X V mu hm B hB d e he hBasis p
    (test f) (ltW hp) (hTestCoeff f hf).
  have hLe : np (length (test f)) <= np f.
    apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hTestL.2.1 hf)=> x.
    by rewrite ger0_norm ?inner_norm_nonnegative // /test inner_normZ; exact: hScale.
  exact: le_trans (hL (test f) (hTestCoeff f hf) hTestL.2.1) (@ler_wpM2l R b hb _ _ hLe).
have hpq : is_lp_conjugate_pair p%:E q%:E by left; exists p.
exists g; split; first by move=> i; exact: (hCoord i).1.
split=> //; split; last exact: hRep.
rewrite (@lp_functional_density_norm R X mu hm p%:E q%:E A (length g) hpq hDense).
exact: (@function_operator_seminorm_least_bound R X Lp A np b hb hA).
Qed.
Theorem menne_3_2_gradient_density_sharp_bound :
  1 < p -> 0 <= b ->
  (forall f : F, (forall i, Lp (fun x => coord i (f x))) ->
    Lp (length f) -> `|L f| <= b * np (length f)) ->
  exists g : X -> V,
    Lq (length g) /\ (nq (length g) <= b%:E)%E /\
    forall f : F, (forall i, Lp (fun x => coord i (f x))) ->
      is_measure_integral mu
        (real_total_integrand (fun x => B (f x) (g x))) (L f)%:E.
Proof.
move=> hp hb hL.
have [g [_ h]] := menne_3_2_gradient_density_sharp_coordinates hp hb hL.
by exists g.
Qed.
End SharpDensity.
