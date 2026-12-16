(** Menne (2013), Theorem 3.2, p. 722. The finite coordinate
    representation yields a measurable vector field with an Lp norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric OrthonormalFamilies LinearBasis
  FiniteDualDimension FiniteCoordinateMeasurability OrthonormalBilinearCoordinates
  MeasureUP MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP SummableRealNormed TotalVectorNormIntegrability
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormOrder TotalScalarLpNormLaws
  TotalScalarMeasurability LinfinitySequenceEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientDensityNorm.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable d : nat.
Variable e : 'I_d -> V.
Hypothesis he : orthonormal_family B e.
Hypothesis hBasis : is_basis e.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation coord := (dual_basis hBasis).
Variables (q : R) (g : X -> V).
Local Notation size := (total_scalar_lp_norm mu q%:E).
Local Notation Lq := (total_scalar_lp mu q%:E).

Theorem menne_3_2_gradient_density_norm_bound :
  1 <= q -> (forall i, Lq (fun x => coord i (g x))) ->
  is_measure_measurable_function mu (partial_function_total
    (fun x => (g x : real_norm_metric_space hN))) /\
  Lq (fun x => N (g x)) /\
  (size (fun x => N (g x)) <= \sum_i size (fun x => coord i (g x)))%E.
Proof.
move=> hq hCoord.
have hqe : (1 <= q%:E)%E by rewrite lee_fin.
have hg : is_measure_measurable_function mu (partial_function_total
    (fun x => (g x : real_norm_metric_space hN))).
  apply: (@finite_coordinate_field_measurable R X V N hN d e hBasis mu hm g)=> i.
  exact: (@total_scalar_real_measurable R X mu hm _ (hCoord i).2.1).
split; first exact: hg.
have hl : is_measure_measurable_function mu (total_scalar_function (fun x => N (g x))).
  exact: (@real_integrand_measurable_scalar_norm R X mu hm _
    (@total_vector_norm_integrand_measurable R X V N hN mu hm g hg)).
pose part i x := (coord i (g x) : R).
have hAbs i : Lq (fun x => `|part i x|).
  exact: (@total_scalar_lp_absolute R X mu hm q%:E _ (hCoord i)).
have hAbsNorm i : size (fun x => `|part i x|) = size (part i).
  have hM := (hAbs i).2.1.
  have hI := (hCoord i).2.1.
  apply/eqP; rewrite eq_le; apply/andP; split;
    apply: (@total_scalar_lp_norm_order R X mu hm q%:E _ _ hqe) => //;
    by move=> x; rewrite normr_id.
have hSum (s : seq 'I_d) : Lq (fun x => \sum_(i <- s) `|part i x|) /\
    (size (fun x => (\sum_(i <- s) `|part i x|)%R) <= \sum_(i <- s) size (part i))%E.
  elim: s=> [|i s [hMember hBound]].
  - have hZero : (fun x => \sum_(j <- [::]) `|part j x|) = (fun _ : X => 0).
      by apply: funext=> x; rewrite big_nil.
    rewrite hZero big_nil; split.
    + exact: (@total_scalar_lp_zero R X mu hm q%:E hqe).
    + by rewrite (@total_scalar_lp_norm_zero R X mu hm q%:E hqe).
  have hAdd : (fun x => \sum_(j <- i::s) `|part j x|) =
      (fun x => `|part i x| + \sum_(j <- s) `|part j x|).
    by apply: funext=> x; rewrite big_cons.
  rewrite hAdd big_cons; split.
  - exact: (@total_scalar_lp_add R X mu hm q%:E _ _ (hAbs i) hMember).
  apply: le_trans (@total_scalar_lp_norm_triangle R X mu hm q%:E _ _ hqe
    (hAbs i).2.1 hMember.2.1) _.
  by rewrite hAbsNorm; exact: leeD (lexx _) hBound.
have [hM hLe] := hSum (index_enum 'I_d).
have hPoint x : `|N (g x)| <= `|(\sum_i `|part i x|)|.
  have hSum0 : 0 <= \sum_i `|part i x| by apply: sumr_ge0=> i _; exact: normr_ge0.
  rewrite (ger0_norm (inner_norm_nonnegative hB (g x))) (ger0_norm hSum0).
  rewrite {1}(@orthonormal_basis_vector_expansion R V [the finType of 'I_d] e hBasis (g x)).
  apply: le_trans (real_seminorm_sum hN.1 _) _.
  apply: ler_sum=> i _.
  have hUnit : N (e i) = 1.
    apply: (@inner_norm_value R V B hB (e i) 1) ler01 _.
    by rewrite expr1n (orthonormal_diagonal he i).
  by rewrite inner_normZ hUnit mulr1.
split.
- exact: (@total_scalar_lp_domination R X mu hm q%:E _ _ hM hl hPoint).
apply: le_trans (@total_scalar_lp_norm_order R X mu hm q%:E _ _ hqe hl hM.2.1 hPoint) _.
exact: hLe.
Qed.
End GradientDensityNorm.
