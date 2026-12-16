(** MK2, Lemma 6.11, p. 18, (3). Estimate the difference of the
    densities of T_(A_t) and the Laplacian in the original Lp norm
    by the lengths of the second and first weak derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SymmetricForms SymmetricOperatorNorm EllipticSymbolOperator.
From MK2 Require Import Ellipticity.
From MK2 Require Import CoefficientPath WeakEllipticFlux WeakFluxDivergence
  CoefficientPerturbationPointwise CoefficientPerturbationLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletPerturbationEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation ex := (@coordinate_basis R m).
Local Notation B := (S_m H R^o 2).
Local Notation standard := (@mk2_6_5_laplacian_form R m k).
Local Notation coeff := (@elliptic_coefficient R m k).
Local Notation norm := (symmetric_operator_norm GH.1 (fun t : R^o => (`|t|)%R)).
Variables (A : X -> B) (Dz : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R).
Variable DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o.
Variable t : R.
Local Notation At := (@mk2_6_11_path_coefficient R m k A t).
Local Notation Q := (@mk2_6_11_weak_flux_partial R m k At Dz W DA).
Local Notation Q0 := (@mk2_6_11_weak_flux_partial R m k (fun _ => standard) Dz W (fun _ _ _ _ _ => 0)).
Local Notation St := (@mk2_6_11_weak_flux_density R m k Q).
Local Notation S0 := (@mk2_6_11_weak_flux_density R m k Q0).
Local Notation Aerr x := (fun i j a b => coeff (At x) i j a b-coeff standard i j a b).
Local Notation Ap x := (fun i j a b => DA i j a b x (ex i)).
Local Notation G x := (fun a b => Dz x (ex a) b).
Local Notation W0 x := (fun i a b => W i a b x).
Local Notation coord x := (@mk2_6_11_coordinate_perturbation R m k (Aerr x) (Ap x) (G x) (W0 x)).
Local Notation len := (fun x : T => NY (S0 x-St x)).
Local Notation dimension_factor := ((k * m * m * k)%:R : R).

Local Lemma mk2_6_11_path_density_difference x : St x-S0 x = coord x.
Proof.
apply/ffunP=> j.
rewrite ffunE /mk2_6_11_weak_flux_density /mk2_6_11_coordinate_perturbation !ffunE -sumrB.
apply: eq_bigr=> i _.
rewrite /mk2_6_11_weak_flux_partial -sumrB.
apply: eq_bigr=> a _; rewrite -sumrB.
apply: eq_bigr=> b _.
change (coeff (At x) i j a b * W i a b x + DA i j a b x (ex i) * G x a b -
    (coeff standard i j a b * W i a b x + (0 : Hom X R^o) (ex i) * G x a b) =
    Aerr x i j a b * W i a b x + DA i j a b x (ex i) * G x a b).
rewrite hom_zeroE mul0r addr0.
ring.
Qed.

Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 <= p.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Theorem mk2_6_11_path_perturbation_estimate (epsilon Lambda : R) (w g : X -> R) :
  0 <= t <= 1 -> 0 <= epsilon -> 0 <= Lambda ->
  L w -> L g -> (forall x, 0 <= w x) -> (forall x, 0 <= g x) ->
  @is_measure_measurable_function R T
    [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
    mu (total_scalar_function len) ->
  measure_almost_everywhere mu [set x : T |
    (norm (A x-standard)%R <= epsilon%:E)%E /\
    (forall i j a b, `|Ap x i j a b| <= Lambda) /\
    (forall a b, `|G x a b| <= g x) /\
    (forall i a b, `|W0 x i a b| <= w x)] ->
  L len /\ N len <= dimension_factor*(epsilon*N w+Lambda*N g).
Proof.
move=> ht he hLambda hw hg hw0 hg0 hM hBounds.
have hD : 0 <= dimension_factor by rewrite ler0n.
have hPoint : measure_almost_everywhere mu
    [set x : T | `|len x| <= dimension_factor*(epsilon*w x+Lambda*g x)].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hBounds)=> x [hA [hDiff [hG hW]]].
  have hA' := @mk2_6_11_path_entry_perturbation_bound R m k A t x epsilon ht hA.
  have hB := @mk2_6_11_coordinate_perturbation_bound R m k (Aerr x) (Ap x) (G x) (W0 x)
    epsilon Lambda (g x) (w x) he hLambda hA' hDiff hG hW.
  change (`|NY (S0 x-St x)| <= dimension_factor*(epsilon*w x+Lambda*g x)).
  rewrite (ger0_norm (inner_norm_nonnegative hY _)) -opprB inner_normN.
  by rewrite mk2_6_11_path_density_difference.
exact (@mk2_6_11_perturbation_lp_of_pointwise R T mu hm p len w g dimension_factor
  epsilon Lambda hD he hLambda hM hw hg hw0 hg0 hPoint).
Qed.
End DirichletPerturbationEstimate.
