(** OpenAI (2026), Lemma 7.1. The flux and the gradient of the smooth density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitMomentTensor
  FitJacobi FitJacobiExpansion FitMomentOperator FitResolvent FitEllipticMap FitSystemInterior
  FitRows FitBootstrap FitHomogeneous FitApproximation.
From OpenAI2026aer Require Import FitProjected FitDensityRule FitProjectedMass FitProjectedFlux
  FitFields FitProjectedData FitMatrix FitSmallFlux FitSmallGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairFlux.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Variable l : nat.
Local Notation J := [the finType of 'I_l].
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).

Local Notation tensor := (J -> 'I_m -> 'I_m -> coeff).
Local Notation plust a b := (fun r i j => add (a r i j) (b r i j)).
Local Notation plusf a b := (fun r i => add (a r i) (b r i)).

Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation cst := (@aer_fit_constant R m).
Variables (G : base) (Z : drift).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation source := (@aer_fit_jacobi_source m J).
Local Notation first := (@aer_fit_jacobi_first m J).
Local Notation second := (@aer_fit_jacobi_second m J).
Local Notation c := (@aer_fit_jacobi_coefficient R m J G D Z).
Local Notation P := (@aer_fit_balance R m J Z).
Local Notation op0 := (@aer_fit_jacobi R m J G D Z).
Local Notation div0 := (@aer_fit_tensor_flux R m J).

Local Notation Q := ((m+2)%:Z).
Local Notation s := (-Q).
Local Notation t := (s-1).
Local Notation flux := (@aer_fit_moment_flux R m G).
Variables (data : @aer_fit_fields R m l) (slope : flow) (z : coeff) (A a : R).
Local Notation u := (aer_fit_field_mass data).
Local Notation hor := (aer_fit_field_horizontal data).
Local Notation div i k := (\sum_(j<m) d j (hor i j) k).
Hypothesis main : @aer_fit_projected_data R m l data Z slope G z a A.
Variables (b w0 eta : coeff) (B0 C0 K0 L0 P0 : R).
Hypotheses (bc : W s b B0)
  (zc : W `|t| z C0) (wc : W `|s| w0 K0)
  (ec : W (`|t|+1) eta L0)
  (inside : mul eta w0 = eta) (inner : mul eta z = eta)
  (close : W s (mul w0 (sub u b)) (P0*a))
  (gc : forall i j, W `|s| (G i j) 2).


(** Source for [aer_fit_inner_flux]: blueprint eq:ce:moment.
    A smaller test may be used in the original horizontal
    equation, before replacing the projected mass. *)
Lemma aer_fit_inner_flux i : E t eta (fun k => div i k) zero.
Proof.
have [first second eqn] := aer_fit_mass_flux main i.
have low : `|t| <= `|t|+1 by rewrite lerDl ler01.
have ec0 := aer_fit_wiener_order low (le_refl _) ec.
split=> //.
have [B bc0] := first.
have [C1 cc0] := second.
by rewrite -(aer_fit_absorb ec0 zc inner bc0) eqn (aer_fit_absorb ec0 zc inner cc0).
Qed.

(** Source for [aer_fit_pair_flux]: blueprint eq:ce:moment.
    The metric flux of the smooth density is small to first
    order, with no error from the slope of the graph. *)
Theorem aer_fit_pair_flux i :
  W t (mul (sq eta) (flux b i)) (L0*L0*(M*(A+2*P0))*a).
Proof.
have flux0 := @aer_fit_smoothed_flux R m t b u eta w0 G hor B0 2 A L0 K0 (P0*a).
rewrite subrK in flux0.
have bd := flux0 bc (aer_fit_mass_bound main) gc ec wc inside close
  (A*a) (aer_fit_metric_bound main) aer_fit_inner_flux i.
have same : L0*L0*(M*(A*a+2*(P0*a))) = L0*L0*(M*(A+2*P0))*a by ring.
by rewrite same in bd.
Qed.

(** Source for [aer_fit_pair_gradient]: blueprint eq:ce:moment.
    To estimate the oscillation alone it suffices to add
    the size of the metric perturbation to the amplitude. *)
Theorem aer_fit_pair_gradient eps :
  0 <= P0 -> 0 <= eps ->
  (forall i j, W `|s| (D i j) eps) ->
  forall i, W t (mul (sq eta) (d i b)) (L0*L0*(M*(A+P0))*(a+eps)).
Proof.
move=> pp ep delta i.
have flux0 := @aer_fit_small_gradient R m t b u eta w0 G hor B0 2 A L0 K0 (P0*a).
rewrite subrK in flux0.
have bd := flux0 bc (aer_fit_mass_bound main) gc ec wc inside close
  (A*a) eps (aer_fit_metric_bound main) delta aer_fit_inner_flux i.
apply: (aer_fit_wiener_order (le_refl _) _ bd).
have le : A*a+eps*A+P0*a <= (A+P0)*(a+eps).
  rewrite -subr_ge0 (_ : _ - _ = P0*eps) ?mulr_ge0 //; ring.
rewrite -[L0*L0*_*_]mulrA -[M*_*_]mulrA.
apply: ler_wpM2l; first by rewrite -expr2 sqr_ge0.
exact (ler_wpM2l (ler0n R m) le).
Qed.
End FitPairFlux.
