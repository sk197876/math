(** MK2, Lemma 6.11, p. 18, (4). Identify the Lebesgue
    norm used by the gradient representation with the scalar
    norm of the Hilbert length. The orthonormal coordinates
    lie in the same Lebesgue space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  RealMetricBackground NormMetricScaleContinuity LinearBasis FiniteDualDimension OrthonormalFamilies InnerPolarity InnerPolaritySurjection InnerNormalization
  OneFormLinear TotalMeasurableFunctionSpace MeasureLpNormTotal SubspaceCarrier TopologicalBorel BorelFunctionUP BorelFunctionBasic
  MeasurableFunctionUP MeasurableTotalBasic MeasurableNormedFunctionUP PartialFunctionBasic
  PartialNormPower ExtendedPositivePower MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureUP MeasureLpNormUP MeasureLpNorm MeasureExponentDomain TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarLpClosure TotalScalarLpLattice.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientLpNorm.
Variables (R : realType) (E : choiceType) (V : lmodType R).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Local Notation len := (inner_norm hB).
Local Notation hLen := (inner_norm_real_norm hB).
Local Notation M := (real_norm_metric_space hLen).
Local Notation F := (GRing.Lmodule.clone R (E -> M) _).
Local Notation S := (@total_measurable_normed_subspace R E V len hLen mu hm).
Local Notation value := (@subspace_val R F S).
Local Notation W := (subspace_space S).
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Theorem mk2_6_11_measurable_gradient_normE (w : W) :
  L (fun x => len (value w x)) ->
  @total_measurable_lp_norm R E V len hLen mu hm p w = (N (fun x => len (value w x)))%:E.
Proof.
move=> hw.
pose u := value w.
pose f := fun x => len (u x).
pose q := @measure_lp_norm R E M mu len p (partial_function_total u).
have [_ [a [hInt hEq]]] := @measure_lp_norm_specification R E V len hLen mu p
  (partial_function_total u) hm hp (@subspace_valP R F S w).1.
have hI : is_measure_integral mu (partial_norm_power (fun z : R^o => `|z|) p (total_scalar_function f)) a.
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  rewrite /partial_norm_power /=.
  split.
  - move=> [v [hv hz]]; have e : u x=v := hv.
    exists (f x); split=> //.
    by rewrite (ger0_norm (inner_norm_nonnegative hB _)) /f e.
  move=> [v [hv hz]]; have e : f x=v := hv.
  exists (u x); split=> //.
  by move: hz; rewrite -e (ger0_norm (inner_norm_nonnegative hB _)).
have hN := @measure_lp_norm_of_integral R E R^o (fun z : R^o => `|z|)
  (scalar_absolute_value_norm R) mu p (total_scalar_function f) a hm hp hw.2.1 hI.
have hE := @finite_total_scalar_lp_norm_exact R E mu hm p%:E f hw.
change ((N f)%:E = measure_lp_norm mu (fun z : R^o => `|z|) p (total_scalar_function f)) in hE.
change (q = (N f)%:E).
by rewrite /q hEq hE hN.
Qed.

Variables (d : nat) (e : 'I_d -> V).
Hypotheses (he : is_basis e) (hO : orthonormal_family B e).

Theorem mk2_6_11_measurable_gradient_dual_coordinate_lp (w : W) i :
  L (fun x => len (value w x)) -> L (fun x => dual_basis he i (value w x)).
Proof.
move=> hw.
have heN : len (e i) = 1 := @orthonormal_norm1 R V B hB [the finType of 'I_d] e hO i.
have eB : forall v, dual_basis he i v=B v (e i).
  move=> v.
  by rewrite -(@inner_polarity_orthonormal_dual R V B hB d e he hO i) one_homE inner_polarityE.
under eq_fun do rewrite eB.
have hF := (@subspace_valP R F S w).1.
have hLip : continuous (fun z : M => (B z (e i) : real_norm_metric_space (scalar_absolute_value_norm R))).
  apply: (@metric_fixed_lipschitz_continuous R M _ _ 1 ler01)=> u v.
  change (`|B u (e i)-B v (e i)| <= 1*len (u-v)).
  rewrite -(bilBl (inner_bilinear hB)) mul1r.
  by move: (@inner_cauchy R V B hB (u-v) (e i)); rewrite heN mulr1.
have hM := @measurable_total_borel_postcomposition R E M _ mu hm (value w) _ hF (continuous_borel_function hLip).
apply: (@total_scalar_lp_domination R E mu hm p%:E _ _ hw hM)=> x.
rewrite (ger0_norm (inner_norm_nonnegative hB _)).
by move: (@inner_cauchy R V B hB (value w x) (e i)); rewrite heN mulr1.
Qed.
End DirichletGradientLpNorm.
