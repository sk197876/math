(** Giusti (2003), Theorem 10.15, pp. 368–369. The scalar
    L2 pairing used to construct the gradient energy space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Bilinear ModuleQuotient SubspaceCarrier
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureNonnegativeIntegral RealTotalCharacteristicBounds
  MeasureIntegralBounds PartialNormPower PartialFunctionUP MeasureLpNorm MeasureLpNormUP
  ExtendedPositivePower RealNormUP NormMetric RealPower RealPowerNaturalHausdorff SobolevSquareIntegral
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  TotalScalarLpNormLaws TotalScalarPairingValue TotalLpPairingBound TotalLpPairingLinear FunctionLatticeSeminormUP
  ConjugateExponents LpConjugatePair.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SquareIntegrablePairing.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation two := ((2:R)%:E).
Local Notation L2 := (total_scalar_lp mu two).
Local Notation norm := (finite_total_scalar_lp_norm mu two).

Definition giusti_ltwo_subspace : subspace F.
Proof.
refine (@Subspace R F L2 _ _ _).
- have hp : (1 <= two)%E by rewrite lee_fin ler1n.
  exact: (@total_scalar_lp_zero R X mu hm two hp).
- move=> f g hf hg; exact: (@total_scalar_lp_add R X mu hm two f g hf hg).
- move=> s f hf; exact: (@total_scalar_lp_scale R X mu hm two s f hf).
Defined.

Local Notation V := (subspace_space giusti_ltwo_subspace).
Local Notation valF := (@subspace_val R F giusti_ltwo_subspace).

Definition giusti_ltwo_pairing (f g : V) : R^o := total_scalar_pairing mu (valF f) (valF g).

Lemma giusti_ltwo_conjugate_pair : is_lp_conjugate_pair two two.
Proof.
left; exists (2:R).
have he : (2:R)-1 = 1 by ring.
by rewrite /finite_conjugate_exponent he divr1 ltr1n.
Qed.

Lemma giusti_ltwo_pairing_integral (f g : V) :
  is_measure_integral mu (real_total_integrand (fun x => valF f x * valF g x))
    (giusti_ltwo_pairing f g)%:E /\
  `|giusti_ltwo_pairing f g| <= norm (valF f) * norm (valF g).
Proof.
exact: (@total_lp_pairing_specification_and_bound R X mu hm two two (valF f) (valF g)
  giusti_ltwo_conjugate_pair (subspace_valP f) (subspace_valP g)).
Qed.

Lemma giusti_ltwo_pairing_symmetric (x y : V) : giusti_ltwo_pairing x y = giusti_ltwo_pairing y x.
Proof. exact: total_scalar_pairing_commute. Qed.

Lemma giusti_ltwo_pairing_bilinear : @bilinear R V V R^o giusti_ltwo_pairing.
Proof.
have hLeft y : linear (giusti_ltwo_pairing^~ y).
  move=> c x z.
  have hL := @total_lp_pairing_linear R X mu hm two two (valF y)
    giusti_ltwo_conjugate_pair (subspace_valP y).
  have hC := @total_scalar_lp_scale R X mu hm two c (valF x) (subspace_valP x).
  rewrite /giusti_ltwo_pairing linearD linearZ.
  change (total_scalar_pairing mu (fun t => c*valF x t + valF z t) (valF y) =
    c*total_scalar_pairing mu (valF x) (valF y) + total_scalar_pairing mu (valF z) (valF y)).
  by rewrite (hL.1 _ _ hC (subspace_valP z)) (hL.2 c _ (subspace_valP x)).
split; first exact: hLeft.
move=> y c x z.
by rewrite !(giusti_ltwo_pairing_symmetric y) hLeft.
Qed.

Theorem giusti_ltwo_pairing_square (f : V) :
  giusti_ltwo_pairing f f = (norm (valF f))^+2.
Proof.
pose u := valF f.
pose a := giusti_ltwo_pairing f f.
have hu : L2 u := subspace_valP f.
have [hi _] := giusti_ltwo_pairing_integral f f.
have hSq : is_measure_integral mu (real_total_integrand (fun x => (u x)^+2)) a%:E.
  have hEq : (fun x => (u x)^+2) = (fun x => u x*u x) by apply: funext=> x; rewrite expr2.
  by rewrite hEq.
have hPow : is_measure_integral mu (partial_norm_power (fun z : R^o => `|z|) 2
    (total_scalar_function u)) a%:E.
  apply: (measure_integral_graph_equivalent _ hSq)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  have he : real_power `|u x| 2 = (u x)^+2.
    by rewrite (@real_power_natural_exponent R `|u x| 2) ?normr_ge0 // -normrX ger0_norm ?sqr_ge0.
  split.
  - move=> hz; exists (u x); by rewrite he.
  - move=> [y [hy hz]]; change (u x=y) in hy.
    by move: hz; rewrite -hy he.
have h2 : (1 <= (2:R)) by rewrite ler1n.
have hA : 0 <= a.
  have hPos := @real_total_nonnegative_almost R X mu hm (fun x => (u x)^+2) (fun _ => sqr_ge0 _).
  have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ hSq.1 hPos.
  by move: hI0; rewrite (measure_integral_unique hI hSq) lee_fin.
have hN := @measure_lp_norm_of_integral R X R^o (fun z : R^o => `|z|)
  (scalar_absolute_value_norm R) mu 2 (total_scalar_function u) a%:E hm h2 hu.2.1 hPow.
rewrite /extended_positive_power sobolev_square_root_power // in hN.
have hE := @finite_total_scalar_lp_norm_exact R X mu hm two u hu.
change ((norm u)%:E = measure_lp_norm mu (fun z : R^o => `|z|) 2 (total_scalar_function u)) in hE.
rewrite hN in hE.
by rewrite (EFin_inj hE) sqr_sqrtr.
Qed.
End SquareIntegrablePairing.
