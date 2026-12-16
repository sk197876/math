(** Menne (2013), Theorem 3.2, p. 722. Recover the representing
    vector field of the extended test-gradient functional by applying
    Federer's scalar representation in an orthonormal basis. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Bilinear InnerProductUP OrthonormalFamilies
  Hom Biorthogonal LinearBasis FiniteDualDimension OrthonormalBilinearCoordinates
  MeasureUP MeasureIntegralUP SummableRealFunctionUP FiniteSignedRealIntegral
  RealMetricBackground TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP FunctionOperatorSeminorm
  LpConjugatePair ConjugateExponents LpLinearFunctionalRepresentation
  LpFunctionalDensityUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientDensity.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable mu : set X -> \bar R.
Hypothesis hmu : is_measure mu.
Variable B : V -> V -> R.
Hypothesis hB : @bilinear R V V R^o B.
Variable I : finType.
Variable e : I -> V.
Hypothesis he : orthonormal_family B e.
Hypothesis hBasis : is_basis e.
Local Notation F := (GRing.Lmodule.clone R (X -> V) _).
Local Notation coord := (dual_basis hBasis).
Variable L : {linear F -> R^o}.
Variables p b : R.
Local Notation q := (finite_conjugate_exponent p).
Local Notation Lp := (total_scalar_lp mu p%:E).
Local Notation Lq := (total_scalar_lp mu q%:E).
Local Notation normp := (finite_total_scalar_lp_norm mu p%:E).
Local Notation normq := (total_scalar_lp_norm mu q%:E).
Local Notation component i f := (L (fun x => f x *: e i)).

Theorem menne_3_2_gradient_density_coordinates :
  1 < p -> 0 <= b ->
  (forall i f, Lp f -> `|component i f| <= b * normp f) ->
  exists g : X -> V,
    (forall i, Lq (fun x => coord i (g x)) /\
      (normq (fun x => coord i (g x)) <= b%:E)%E) /\
    forall f : F, (forall i, Lp (fun x => coord i (f x))) ->
      is_measure_integral mu
        (real_total_integrand (fun x => B (f x) (g x))) (L f)%:E.
Proof.
move=> hp hb hBound.
have hpq : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have hScalar i : exists k : X -> R,
    is_lp_functional_density mu p%:E q%:E (fun f => component i f) k /\
    (normq k <= b%:E)%E.
  pose A (f : X -> R) := component i f.
  have hLinear : is_linear_functional_on_functions Lp A.
    split.
    - move=> f g hf hg.
      have ee : (fun x => (f x + g x) *: e i) =
          ((fun x => f x *: e i) + (fun x => g x *: e i) : F).
        by apply: funext=> x; rewrite scalerDl.
      by rewrite /A ee linearD.
    - move=> c f hf.
      have ee : (fun x => (c * f x) *: e i) = (c *: (fun x => f x *: e i) : F).
        apply: funext=> x.
        change ((c * f x) *: e i = c *: (f x *: e i)).
        by rewrite scalerA.
      by rewrite /A ee linearZ.
  have hb' := @function_operator_seminorm_least_bound R X Lp A normp b hb (hBound i).
  have hFin := le_lt_trans hb' (ltry b).
  have hpInf : p%:E <> (+oo : \bar R)%E by [].
  have hqInf : q%:E <> (+oo : \bar R)%E by [].
  have [_ [k [hk [hNorm _]]]] := @lp_linear_functional_representation R X mu hmu
    p%:E q%:E A hpq hLinear hFin (fun h => False_rect _ (hqInf h))
    (fun h => False_rect _ (hpInf h)).
  exists k; by rewrite hNorm.
have [k hK] := choice hScalar.
pose g x := \sum_i k i x *: e i.
have hCoord i x : coord i (g x) = k i x.
  apply: (@biorthogonal_sum R V I coord e _ (fun j => k j x) i)=> j l.
  by rewrite dual_basisE eq_sym.
exists g; split.
- move=> i; have eK : (fun x => coord i (g x)) = k i by apply: funext.
  by rewrite eK; split; [exact: (hK i).1.1 | exact: (hK i).2].
move=> f hf.
pose fpart i : F := fun x => coord i (f x) *: e i.
have fSum : (\sum_i fpart i) = f.
  apply: funext=> x.
  by rewrite fct_sumE; exact: esym (@orthonormal_basis_vector_expansion R V I e hBasis (f x)).
have hInt := @finite_signed_real_sum_integral R X I mu hmu
  (index_enum I) (fun i x => (coord i (f x) * k i x : real_line_metric R))
  (fun i => L (fpart i)) (fun i _ => (hK i).1.2 _ (hf i)).
have eInt : (fun x => \sum_i coord i (f x) * k i x) = (fun x => B (f x) (g x)).
  apply: funext=> x.
  rewrite (@orthonormal_basis_bilinear_coordinates R V B hB I e he hBasis (f x) (g x)).
  by apply: eq_bigr => i _; rewrite hCoord.
change (is_measure_integral mu (real_total_integrand (fun x => \sum_i coord i (f x) * k i x))
  (\sum_i L (fpart i))%:E) in hInt.
by rewrite -linear_sum fSum eInt in hInt.
Qed.
End GradientDensity.
