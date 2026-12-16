(** OpenAI (2026), Lemma 7.1. Division of the projected first moment by the density *)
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
  FitFields FitProjectedData.
From OpenAI2026aer Require Import FitProjectedPair FitPairFlux.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import FitCharacter FitEvaluation FitRecovery FitPairSolution FitPairAnchor.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairPrepare.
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
Variables (T : int) (eps : R) (n : nat) (B0 C0 A : R).
Local Notation Q := ((m+2)%:Z).
Local Notation s := (-Q).
Local Notation t := (s-2).
Local Notation auxiliary := (`|s|+n%:Z+4).
Local Notation J1 := [the finType of 'I_1].
Local Notation single :=
  ([the finType of ((pair * (bool*bool)) + ((J1 * pair) * bool))%type]).
Local Notation H0 := ((1+m%:R)^+2*(1+B0)+1).
Local Notation budget I := (@aer_fit_interior_budget R m I B0 (2*eps) (C0*C0)).
Local Notation gain I := ((@aer_fit_interior_cost R (budget I) n).1).
Local Notation cost I u := (M*(M*u)+#|I|%:R*(M*(eps*(M*u)))).
Local Notation massPrice u := (2*(H0*cost J1 u)).
Local Notation heightPrice u := (2*(H0*(u+cost J u))).
Local Notation op1 := (@aer_fit_density_laplacian R m G).
Local Notation restrict := (@aer_fit_cut_system R m J).
Local Notation sizes := (@aer_fit_pair_cost R m l eps n B0 C0 A).
Variables (b z : coeff) (data : @aer_fit_fields R m l) (slope : flow) (a : R).
Local Notation u := (aer_fit_field_mass data).
Local Notation U := (aer_fit_field_height data).
Local Notation hor := (aer_fit_field_horizontal data).
Local Notation normal := (aer_fit_field_normal data).
Local Notation firstMom := (aer_fit_field_tensor data).
Local Notation defect := (@aer_fit_flux_defect R m J Z slope hor normal).
Hypotheses (bottom : `|s|+2 <= T) (ep : 0 <= eps) (bp : 0 <= B0)
  (gb : forall i j, W (T+2) (G i j) 2)
  (db : forall i j, W (T+2) (D i j) eps)
  (zb : forall r h i, W T (Z r h i) eps)
  (order : s+n%:Z = T+2)
  (unit : b 0 = 1) (bb : W T b B0) (zc : W auxiliary z C0)
  (small1 : H0*(#|single|%:R*(2*eps)) <= 1/2)
  (small : H0*(#|labels|%:R*(2*eps)) <= 1/2)
  (off : mul (sq z) b = zero)
  (ap : 0 <= A) (amp : 0 <= a <= 1)
  (main : @aer_fit_projected_data R m l data Z slope G z a A).


Variables (w0 : coeff) (B delta : R).
Local Notation L0 := (B*sizes.1.2).
Local Notation bound := (B*B*(M*(A+L0))*(a+delta)).
Local Notation err := (B*B*(M*(A+2*L0))*a).
Local Notation flux := (@aer_fit_moment_flux R m G).
Hypotheses (wc : W auxiliary w0 B) (wz : mul w0 (sq z) = w0)
  (dp : 0 <= delta) (close : forall i j, W `|s| (D i j) delta).
Variables (eta v x : coeff) (inner radius limit : R).
Local Notation cube := (@aer_fit_cube R m).
Local Notation V := (@aer_fit_function R m).
Local Notation NO := (inner_norm (@euclidean_inner_productP R m)).
Local Notation top := (T+1).
Local Notation anchor := (@aer_fit_pair_anchor R m s top sizes.1.1 B inner L0 (B*B*(M*(A+L0))) limit).
Local Notation reciprocal := (2*(2*B/inner)).
Hypotheses (anchor0 : anchor) (smallA : 0 <= a <= limit)
  (smallD : 0 <= delta <= limit)
  (ec : W (`|s-1|+1) eta B) (ew : mul eta w0 = eta) (ez : mul eta z = eta)
  (e2 : W (T+2) (sq eta) B) (vc : W (T+2) v B) (xc : W (T+2) x B)
  (xw : mul x w0 = x) (xz : mul x z = x) (xz2 : mul x (sq z) = x)
  (xa : W auxiliary x B) (one : radius <= 1)
  (support : forall y, cube y -> V v y != 0 -> NO y <= radius)
  (plateau : forall y, NO y <= radius -> V (sq eta) y = 1)
  (xv : mul x v = x) (lower : inner <= N (mul x u 0)).


(** Source for [aer_fit_pair_prepare]: blueprint eq:ce:moment.
    The same smooth density is used for the displacement
    and for the estimate of its residual. Its reciprocal
    agrees with the inverse on every smaller patch. *)
Theorem aer_fit_pair_prepare :
  exists mass h e, [ /\ W top mass sizes.1.1, S top h (sizes.2.1*a),
    W top e reciprocal,
    (forall y K, W top y K -> mul y v = y -> mul y (mul mass e) = y) &
    (forall i, W (s-1) (mul (sq x) (flux mass i)) err) /\
    forall y K, W auxiliary y K -> mul y (sq z) = y ->
      [ /\ W s (mul y (sub u mass)) (K*sizes.1.2*a),
        S s (restrict y (fun r => sub (U r) (h r))) (K*sizes.2.2*a^+2),
        mul (sq (sq y)) (op1 mass) = zero &
        forall r, mul (sq (sq y)) (op0 h r) = zero ] ].
Proof.
have [mass [h [mc hc grad local]]] :=
  @aer_fit_pair_solution R m l G Z T eps n B0 C0 A b z data slope a
    bottom ep bp gb db zb order unit bb zc small1 small off ap amp main
    w0 B delta wc wz dp close.
have weak := (grad eta ec ew ez).1.
have [near _ _ _] := local x B xa xz2.
have twice : T+2 = top+1 by ring.
have [e [inv mult]] : exists e, W top e reciprocal /\
    forall y K, W top y K -> mul y v = y -> mul y (mul mass e) = y.
  have step := @anchor0 mass u v x (sq eta) A radius a delta.
  rewrite -twice in step.
  exact (step mc
    (aer_fit_mass_bound main) vc xc e2 one support plateau xv lower
    smallA smallD near weak).
have lt : top <= T+2 by rewrite twice lerDl.
have xc1 : W (`|s-1|+1) x B.
  have le : `|s-1|+1 <= T+2.
    apply: le_trans (lerD (ler_normD _ _) (le_refl _)) _.
    rewrite [ `|-(1:int)|]normrN normr1 -addrA.
    apply: le_trans bottom _; by rewrite lerDl.
  exact (aer_fit_wiener_order le (le_refl _) xc).
exists mass, h, e; split=> //.
- exact (aer_fit_wiener_order lt (le_refl _) mc).
- by move=> r; exact (aer_fit_wiener_order lt (le_refl _) (hc r)).
exact (conj (grad x xc1 xw xz).2 local).
Qed.
End FitPairPrepare.
