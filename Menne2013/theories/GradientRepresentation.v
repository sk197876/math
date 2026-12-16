(** Menne (2013), Theorem 3.2, p. 722. Combine Hahn–Banach on the
    test-gradient range with the vector density and its sharp bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom InnerProductUP InnerNorm HilbertFormCompactness
  RealNormUP NormMetric LinearBasis FiniteDualDimension OrthonormalFamilies
  ModuleQuotient SubspaceCarrier FiniteNormMetricPolish SeparableTargetNormedMeasurability
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence PartialFunctionUP
  PartialNormPower PartialFunctionBasic MeasurableNormedFunctionUP
  SummableRealFunctionUP TotalMeasurableFunctionSpace MeasureLpNormTotal
  MeasureLpNorm MeasureLpNormUP MeasureExponentDomain TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents.
From Menne2013 Require Import GradientFunctional GradientDensityNorm.
From Menne2013 Require Import GradientDensitySharp.
From Federer Require Import MeasurableFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientRepresentation.
Variables (R : realType) (X : choiceType) (V D : lmodType R).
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
Local Notation M := (real_norm_metric_space hN).
Local Notation F := (GRing.Lmodule.clone R (X -> M) _).
Local Notation F0 := (GRing.Lmodule.clone R (X -> V) _).
Local Notation A := (@total_measurable_normed_subspace R X V N hN mu hm).
Local Notation E := (subspace_space A).
Local Notation values := (@subspace_val R F A).
Local Notation length f := (fun x : X => N (f x)).
Local Notation coord := (dual_basis hBasis).
Variables (s b : R) (G : Hom D E) (S : Hom D R^o).
Local Notation Ls := (total_scalar_lp mu s%:E).
Local Notation norm_s := (@total_measurable_lp_norm R X V N hN mu hm s).
Local Notation ns := (finite_total_scalar_lp_norm mu s%:E).
Local Notation q := (finite_conjugate_exponent s).

Theorem menne_3_2_represent_test_gradient_field :
  1 < s -> 0 <= b ->
  (forall theta i, Ls (fun x => coord i (values (G theta) x))) ->
  (forall theta, ((`|S theta|)%:E <= b%:E * norm_s (G theta))%E) ->
  exists g : X -> V,
    is_measure_measurable_function mu (partial_function_total (g : X -> M)) /\
    (forall i, total_scalar_lp mu q%:E (fun x => coord i (g x))) /\
    total_scalar_lp mu q%:E (length g) /\
    (total_scalar_lp_norm mu q%:E (length g) <= b%:E)%E /\
    forall theta, is_measure_integral mu
      (real_total_integrand (fun x => B (values (G theta) x) (g x))) (-S theta)%:E.
Proof.
move=> hs hb hGC hS.
have hs1 : 1 <= s := ltW hs.
have hNeg theta : (-S) theta = - S theta.
  by rewrite -[(-S)]scaleN1r hom_scaleE scaleN1r.
have hSN theta : ((`|(-S) theta|)%:E <= b%:E * norm_s (G theta))%E.
  by rewrite hNeg normrN.
have [L [hTest hL]] := @menne_3_2_extend_gradient_functional R D E G (-S)
  norm_s (@total_measurable_lp_norm_seminorm R X V N hN mu hm s hs1) b hb hSN.
pose rho := @subspace_retraction R F A.
have hCopy : linear (fun f : F0 => (f : F)) by move=> c f g.
pose cp := @HomMap R F0 F (fun f => f) (introT (asboolP _) hCopy).
pose L0 := @linear_comp R F0 E R^o L (@linear_comp R F0 F E rho (hom_as_linear cp)).
have hL0 f : L0 (values f) = L f.
  change (L (rho (values f)) = L f).
  by rewrite (@subspace_retractionK R F A f).
have [C [hCc hCd]] := @finite_norm_metric_separable R V N hN d e hBasis.
have hNorm f : Ls (length (values f)) -> norm_s f = (ns (length (values f)))%:E.
  move=> hf.
  pose u := values f.
  pose m := @measure_lp_norm R X M mu N s (partial_function_total u).
  have [_ [a [hInt hEq]]] := @measure_lp_norm_specification R X V N hN mu s
    (partial_function_total u) hm hs1 (@subspace_valP R F A f).1.
  have hInt' : is_measure_integral mu (partial_norm_power (fun z : R^o => `|z|) s
      (total_scalar_function (length u))) a.
    apply: (measure_integral_graph_equivalent _ hInt)=> x z.
    rewrite /partial_norm_power /=.
    split.
    - move=> [v [hv hvz]]; have eV : u x = v := hv.
      exists (N (u x)); split=> //.
      by move: hvz; rewrite -eV ger0_norm ?inner_norm_nonnegative.
    - move=> [v [hv hvz]]; have eV : N (u x) = v := hv.
      exists (u x); split=> //.
      by move: hvz; rewrite -eV ger0_norm ?inner_norm_nonnegative.
  have hN0 := @measure_lp_norm_of_integral R X R^o (fun z : R^o => `|z|)
    (scalar_absolute_value_norm R) mu s (total_scalar_function (length u)) a hm hs1 hf.2.1 hInt'.
  have hE := @finite_total_scalar_lp_norm_exact R X mu hm s%:E (length u) hf.
  change ((ns (length u))%:E = measure_lp_norm mu (fun z : R^o => `|z|) s
    (total_scalar_function (length u))) in hE.
  change (m = (ns (length u))%:E).
  by rewrite /m hEq hE hN0.
have hBound f : (forall i, Ls (fun x => coord i (f x))) ->
    Ls (length f) -> `|L0 f| <= b * ns (length f).
  move=> hFC hf.
  have [hFM _] := @menne_3_2_gradient_density_norm_bound R X V mu hm B hB d e he hBasis
    s f hs1 hFC.
  have hFn : is_measurable_normed_function mu (partial_function_total (f : X -> M)).
    exact: (@separable_target_measurable_normed R X V N hN C mu hm _ hCc hCd hFM).
  pose u := @subspace_lift R F A f hFn.
  have hU : values u = f := @subspace_liftE R F A f hFn.
  have hFu : Ls (length (values u)) by rewrite hU.
  have h := hL u.
  rewrite (hNorm u hFu) hU -EFinM lee_fin in h.
  by rewrite -{1}hU hL0.
have [g [hCoord [hG [hNq hRepr]]]] := @menne_3_2_gradient_density_sharp_coordinates R X V mu hm B hB d e he hBasis
  L0 s b hs hb hBound.
have [hMeas _] := @menne_3_2_gradient_density_norm_bound R X V mu hm B hB d e he hBasis
  q g (ltW (finite_conjugate_exponent_strict hs)) hCoord.
exists g; split=> //; split=> //; split=> //; split=> // theta.
have h := hRepr (values (G theta)) (hGC theta).
by rewrite hL0 hTest hNeg in h.
Qed.
Theorem menne_3_2_represent_test_gradient_functional :
  1 < s -> 0 <= b ->
  (forall theta i, Ls (fun x => coord i (values (G theta) x))) ->
  (forall theta, ((`|S theta|)%:E <= b%:E * norm_s (G theta))%E) ->
  exists g : X -> V,
    total_scalar_lp mu q%:E (length g) /\
    (total_scalar_lp_norm mu q%:E (length g) <= b%:E)%E /\
    forall theta, is_measure_integral mu
      (real_total_integrand (fun x => B (values (G theta) x) (g x))) (-S theta)%:E.
Proof.
move=> hs hb hGC hS.
have [g [_ [_ h]]] := menne_3_2_represent_test_gradient_field hs hb hGC hS.
by exists g.
Qed.
End GradientRepresentation.
