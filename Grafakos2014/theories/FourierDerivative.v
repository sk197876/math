(** Grafakos (2014), Definition 2.2.8 and Proposition 2.2.11(9),
    restricted to one coordinate derivative of a real compactly
    supported class-one function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom InnerNorm InnerMetric RealNormUP NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanLebesgueDimensions MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  RealIntegralFunctional RealIntegralFunctionalUP RegularityByParts
  CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierPhase.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierDerivative.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation cos := (@grafakos_fourier_cos R m).
Local Notation sin := (@grafakos_fourier_sin R m).
Local Notation tau := (2 * @CircularTrigonometry.half_period R).
Local Notation int := (@lattice_measure_integral R X mu (summable_real_functions mu) (fun _ h => h)).

(** The two components of the integral of f(x) exp(-2 pi i x·xi).
    The value is specified at frequencies where both integrands are summable. *)
Definition grafakos_fourier_real_function (f : X -> R^o) (xi : X) : R * R :=
  (int (fun x => cos xi x * f x), - int (fun x => sin xi x * f x)).

Local Lemma fourier_integralE (f : X -> R^o) a :
  is_measure_integral mu (real_total_integrand f) a%:E -> int f = a.
Proof.
move=> ha.
have h := @lattice_measure_integral_specification R X mu (summable_real_functions mu)
  (fun _ hf => hf) f (ex_intro _ a ha).
exact: EFin_inj (measure_integral_unique h ha).
Qed.

Theorem grafakos_fourier_compact_integrable (K : set X) (f : X -> R^o)
    (Df : X -> Hom X R^o) :
  compact [set x : T | K x] ->
  is_norm_class_one_field NX NS setT f Df ->
  (forall x, ~ K x -> f x = 0) ->
  forall xi,
    is_measure_integral mu (real_total_integrand (fun x => cos xi x * f x))
      (grafakos_fourier_real_function f xi).1%:E /\
    is_measure_integral mu (real_total_integrand (fun x => sin xi x * f x))
      (- (grafakos_fourier_real_function f xi).2)%:E.
Proof.
move=> hK hf hOff xi.
have hOpen x : setT x -> norm_domain_interior NX setT x
  by move=> _; exact: norm_full_domain_interior.
have hIncl : K `<=` setT by move=> x _.
have [a ha] := @regularity_product_integral R m setT K hOpen hK hIncl
  (cos xi) f (norm_class_one_zero (@grafakos_fourier_cos_class_one R m xi))
  (norm_class_one_zero hf) hOff.
have [b hb] := @regularity_product_integral R m setT K hOpen hK hIncl
  (sin xi) f (norm_class_one_zero (@grafakos_fourier_sin_class_one R m xi))
  (norm_class_one_zero hf) hOff.
by rewrite /grafakos_fourier_real_function /= opprK (fourier_integralE ha) (fourier_integralE hb).
Qed.

Theorem grafakos_2_2_11_compact_coordinate (K : set X) (f : X -> R^o)
    (Df : X -> Hom X R^o) :
  compact [set x : T | K x] ->
  is_norm_class_one_field NX NS setT f Df ->
  (forall x, ~ K x -> f x = 0) ->
  forall (j : 'I_m) xi,
    grafakos_fourier_real_function (fun x => Df x (@coordinate_basis R m j)) xi =
    let z := grafakos_fourier_real_function f xi in
    (- (tau * xi j) * z.2, (tau * xi j) * z.1).
Proof.
move=> hK hf hOff j xi.
have hOpen x : setT x -> norm_domain_interior NX setT x
  by move=> _; exact: norm_full_domain_interior.
have hIncl : K `<=` setT by move=> x _.
have hCos := @grafakos_fourier_cos_class_one R m xi.
have hSin := @grafakos_fourier_sin_class_one R m xi.
have [a [ha ha']] := @regularity_by_parts R m setT K hOpen hK hIncl
  _ f _ Df j hCos hf hOff.
have [b [hb hb']] := @regularity_by_parts R m setT K hOpen hK hIncl
  _ f _ Df j hSin hf hOff.
have [hc hs] := grafakos_fourier_compact_integrable hK hf hOff xi.
pose k := tau * xi j.
have heCos : (fun x => grafakos_fourier_cos_differential xi x (@coordinate_basis R m j) * f x) =
    (fun x => - k * (sin xi x * f x)).
  by apply: funext=> x; rewrite grafakos_fourier_cos_coordinate /k mulrA.
have heSin : (fun x => grafakos_fourier_sin_differential xi x (@coordinate_basis R m j) * f x) =
    (fun x => k * (cos xi x * f x)).
  by apply: funext=> x; rewrite grafakos_fourier_sin_coordinate /k mulrA.
rewrite heCos in ha'; rewrite heSin in hb'.
have hA := EFin_inj (measure_integral_unique ha'
  (@real_total_integral_scale R X mu hm _ _ (- k) hs)).
have hB := EFin_inj (measure_integral_unique hb'
  (@real_total_integral_scale R X mu hm _ _ k hc)).
rewrite {1}/grafakos_fourier_real_function (fourier_integralE ha) (fourier_integralE hb) hB.
congr (_, _).
by apply: (can_inj opprK); rewrite hA mulrN mulNr opprK.
Qed.
End FourierDerivative.
