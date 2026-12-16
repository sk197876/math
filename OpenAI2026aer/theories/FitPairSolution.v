(** OpenAI (2026), Lemma 7.1. Smooth density and first moment with controlled flux *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairSolution.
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


(** Source for [aer_fit_pair_solution]: blueprint eq:ce:moment.
    The original horizontal balance controls the divergence
    of the metric times the new density. Only the estimate
    for the ordinary gradient involves the distance of the
    metric from the identity. *)
Theorem aer_fit_pair_solution :
  exists v h, [ /\ W (T+2) v sizes.1.1, S (T+2) h (sizes.2.1*a),
    (forall eta, W (`|s-1|+1) eta B -> mul eta w0 = eta -> mul eta z = eta ->
       (forall i, W (s-1) (mul (sq eta) (d i v)) bound) /\
       (forall i, W (s-1) (mul (sq eta) (flux v i)) err)) &
    forall x K, W auxiliary x K -> mul x (sq z) = x ->
      [ /\ W s (mul x (sub u v)) (K*sizes.1.2*a),
        S s (restrict x (fun r => sub (U r) (h r))) (K*sizes.2.2*a^+2),
        mul (sq (sq x)) (op1 v) = zero &
        forall r, mul (sq (sq x)) (op0 h r) = zero ] ].
Proof.
have [v [vc local]] := @aer_fit_pair_density R m l G Z T eps n B0 C0 A b z
  data slope a bottom ep bp gb db order unit bb zc small1 off ap amp main.
have [h [hc localh]] := @aer_fit_pair_height R m l G Z T eps n B0 C0 A b z
  data slope a bottom ep bp gb db zb order unit bb zc small off ap amp main.
have xp : 0 <= sizes.1.2 := (@aer_fit_pair_price R m l eps B0 A ep bp ap).1.
have pp := mulr_ge0 (aer_fit_wiener_nonnegative wc) xp.
have near := (local w0 B wc wz).1.
have low : `|s| <= T+2.
  apply: le_trans (_ : `|s| <= `|s|+2) _; first by rewrite lerDl.
  apply: le_trans bottom _; by rewrite lerDl.
have bc := aer_fit_wiener_order (le_trans (ler_norm _) low) (le_refl _) vc.
have gc i j := aer_fit_wiener_order low (le_refl _) (gb i j).
have nt : 0 <= n%:Z by [].
have wa : `|s| <= auxiliary by rewrite -addrA lerDl.
have za : `|s-1| <= auxiliary.
  apply: le_trans (ler_normD _ _) _.
  rewrite [ `|-(1:int)|]normrN normr1 -addrA lerD2l.
  apply: le_trans (_ : (1:int) <= 4) _=> //; by rewrite lerDr.
have wc0 := aer_fit_wiener_order wa (le_refl _) wc.
have zc0 := aer_fit_wiener_order za (le_refl _) zc.
exists v, h; split=> //.
- move=> eta ec ew ez; split.
  + exact (@aer_fit_pair_gradient R m l G Z data slope z A a main v w0 eta
    _ C0 B B L0 bc zc0 wc0 ec ew ez near gc delta pp dp close).
  exact (@aer_fit_pair_flux R m l G Z data slope z A a main v w0 eta
    _ C0 B B L0 bc zc0 wc0 ec ew ez near gc).
move=> x K xc xz.
have [vd eqv] := local x K xc xz.
have [hd eqh] := localh x K xc xz.
by split.
Qed.
End FitPairSolution.
