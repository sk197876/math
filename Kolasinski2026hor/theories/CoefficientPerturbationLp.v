(** MK2, Lemma 6.11, p. 18, (3). Integrate the pointwise
    two-term perturbation estimate and apply the Lebesgue norm
    triangle inequality with the original exponents. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasurableFunctionUP MeasurableAlmostModification MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarLpNormOrder TotalScalarLpNormLaws TotalScalarLpAlmostEquality.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoefficientPerturbationLp.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation abs := (fun z : R^o => `|z|).

Local Lemma mk2_6_11_finite_lp_positive_scale (f : X -> R) c :
  0 <= c -> L f -> N (fun x => c*f x) = c*N f.
Proof.
move=> hc hf.
have hL := @total_scalar_lp_scale R X mu hm p%:E c f hf.
have h := @total_scalar_lp_norm_scale R X mu hm p%:E c f hf.1 hf.2.1.
rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm _ _ hL)
  -(@finite_total_scalar_lp_norm_exact R X mu hm _ _ hf) (ger0_norm hc) -EFinM in h.
exact: (EFin_inj h).
Qed.

Theorem mk2_6_11_perturbation_lp_of_pointwise (f w g : X -> R) (D epsilon Lambda : R) :
  0 <= D -> 0 <= epsilon -> 0 <= Lambda ->
  M f -> L w -> L g -> (forall x, 0 <= w x) -> (forall x, 0 <= g x) ->
  measure_almost_everywhere mu [set x | `|f x| <= D*(epsilon*w x+Lambda*g x)] ->
  L f /\ N f <= D*(epsilon*N w+Lambda*N g).
Proof.
move=> hD he hLambda hf hw hg hw0 hg0 hPoint.
pose u x := epsilon*w x.
pose v x := Lambda*g x.
pose b x := D*(u x+v x).
have hu := @total_scalar_lp_scale R X mu hm p%:E epsilon w hw.
have hv := @total_scalar_lp_scale R X mu hm p%:E Lambda g hg.
have huv := @total_scalar_lp_add R X mu hm p%:E u v hu hv.
have hb := @total_scalar_lp_scale R X mu hm p%:E D (fun x => u x+v x) huv.
have hb0 x : 0 <= b x.
  by rewrite /b /u /v mulr_ge0 // addr_ge0 ?mulr_ge0.
pose P : set X := [set x | `|f x| <= b x].
pose f0 x := if pselect (P x) then f x else 0.
have hEq : measure_almost_everywhere mu [set x | f x = f0 x].
  apply: (@measure_almost_everywhere_mono R X mu hm P _ _ hPoint)=> x hx.
  by change (f x = f0 x); rewrite /f0; case: pselect.
have hAlmost : measure_almost_equal mu (total_scalar_function f) (total_scalar_function f0).
  exact: (@measure_almost_equal_total R X S mu f f0).2 hEq.
have hf0 := @measurable_function_almost_equal R X S mu hm _ _ hf hAlmost.
have hDom x : `|f0 x| <= `|b x|.
  rewrite (ger0_norm (hb0 x)) /f0; case: pselect=> hx; first exact: hx.
  by rewrite normr0 hb0.
have hL0 := @total_scalar_lp_domination R X mu hm p%:E b f0 hb hf0 hDom.
have hEq' := @measure_almost_equal_sym R X S mu _ _ hAlmost.
have hLf' := @measure_lp_function_almost_equal R X R^o abs (scalar_absolute_value_norm R)
  mu hm p _ _ ((@total_scalar_lp_finite_equivalence R X mu hm p _).1 hL0) hEq'.
have hLf := (@total_scalar_lp_finite_equivalence R X mu hm p _).2 hLf'.
split=> //.
have hFiniteNorm a : L a -> (N a)%:E = total_scalar_lp_norm mu p%:E a.
  exact: (@finite_total_scalar_lp_norm_exact R X mu hm p%:E a).
have hN0 : N f0 <= N b.
  rewrite -lee_fin (hFiniteNorm _ hL0) (hFiniteNorm _ hb).
  exact: (@total_scalar_lp_norm_order R X mu hm p%:E f0 b hb.1 hf0 hb.2.1 hDom).
have hNf : N f = N f0.
  by rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hm hLf hL0 hEq).
have hT : N (fun x => u x+v x) <= N u+N v.
  rewrite -lee_fin EFinD (hFiniteNorm _ huv) (hFiniteNorm _ hu) (hFiniteNorm _ hv).
  exact: (@total_scalar_lp_norm_triangle R X mu hm p%:E u v hu.1 hu.2.1 hv.2.1).
rewrite hNf.
apply: le_trans hN0 _.
rewrite (@mk2_6_11_finite_lp_positive_scale (fun x => u x+v x) D hD huv).
have hScale := ler_wpM2l hD hT.
by rewrite (@mk2_6_11_finite_lp_positive_scale w epsilon he hw)
  (@mk2_6_11_finite_lp_positive_scale g Lambda hLambda hg) in hScale.
Qed.
End CoefficientPerturbationLp.
