(** OpenAI (2026), Lemma 7.1. Smoothing the horizontal projection of the mass *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitMomentTensor
  FitJacobi FitJacobiExpansion FitMomentOperator FitResolvent FitEllipticMap FitSystemInterior
  FitRows FitBootstrap FitHomogeneous FitApproximation FitProjected FitDensityRule.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProjectedMass.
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
Local Notation J := 'I_1.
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
Variable G : base.
Local Notation Z := (fun (_ _ : J) (_ : 'I_m) => zero).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation source := (@aer_fit_jacobi_source m J).
Local Notation first := (@aer_fit_jacobi_first m J).
Local Notation second := (@aer_fit_jacobi_second m J).
Local Notation c := (@aer_fit_jacobi_coefficient R m J G D Z).
Local Notation P := (@aer_fit_balance R m J Z).
Local Notation op0 := (@aer_fit_jacobi R m J G D Z).
Local Notation div0 := (@aer_fit_tensor_flux R m J).
Variables (t T : int) (eps : R).
Local Notation s := (t+2).
Hypotheses (bottom : `|s|+2 <= T) (ep : 0 <= eps)
  (gb : forall i j, W (T+2) (G i j) 2)
  (db : forall i j, W (T+2) (D i j) eps).
Local Notation cost A := (M*(M*A)+Y*(M*(eps*(M*A)))).

Local Notation flux := (@aer_fit_moment_flux R m G).
Local Notation lift a := (fun _ : J => a).
Local Notation null := (fun (_ : J) (_ : 'I_m) => zero).
Local Notation op1 := (@aer_fit_density_laplacian R m G).

(** Source for [aer_fit_empty_balance]: blueprint ce:fit.
    In the mass equation the horizontal flux is zero by
    stationarity and there is no drift. *)
Lemma aer_fit_empty_balance r : P null r = zero.
Proof.
have vanished := @aer_fit_zero_multiply R m 0 _ _ (@aer_fit_wiener_zero R m 0).
apply: funext=> k; rewrite /P big1.
- rewrite add0r; apply: big1=> _ _; by apply: big1=> i _; rewrite vanished.
by move=> i _; rewrite /d mulr0.
Qed.

(** Source for [aer_fit_mass_equation]: blueprint ce:fit.
    With the drift omitted the moment equation becomes a
    double divergence of the metric times the density. *)
Lemma aer_fit_mass_equation a A :
  W (T+2) a A -> op0 (lift a) ord0 = op1 a.
Proof.
move=> ac.
have tp := le_trans (normr_ge0 _) (@aer_fit_projected_low t T bottom).
have bg i j : W (`|T|+2) (G i j) 2 by rewrite ger0_norm //; exact: gb.
have bd i j : W (`|T|+2) (D i j) eps by rewrite ger0_norm //; exact: db.
have z0 (r h : J) (i : 'I_m) : W `|T| (Z r h i) 0 := @aer_fit_wiener_zero R m _.
apply: funext=> k.
rewrite (@aer_fit_moment_operator R m J G Z T (lift a) A 2 eps 0
  (fun _ => ac) bg bd z0 ord0 k) [\sum_h _]big1 ?addr0 //.
move=> h _; apply: big1=> i _.
have hi : T+1+1 = T+2 by rewrite -addrA.
have bound j : W (T+1) (d j (mul (G i j) a)) (2*A).
  apply: aer_fit_differentiation_bound; rewrite hi.
  exact (aer_fit_multiply_smooth (addr_ge0 tp (ler0n _ _)) (gb i j) ac).
have full := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] (T+1)
  (fun j => d j (mul (G i j) a)) _ bound.
by rewrite (aer_fit_zero_multiply full).
Qed.

Variables (b z : coeff) (B0 C0 : R) (n : nat).
Local Notation H0 := ((1+m%:R)^+2*(1+B0)+1).
Local Notation auxiliary := (`|s|+n%:Z+4).
Local Notation budget := (@aer_fit_interior_budget R m labels B0 (2*eps) (C0*C0)).
Local Notation gain := (@aer_fit_interior_cost R budget n).
Hypotheses (order : s+n%:Z = T+2)
  (unit : b 0 = 1) (bb : W T b B0) (zc : W auxiliary z C0)
  (small : H0*(#|labels|%:R*(2*eps)) <= 1/2)
  (off : mul (sq z) b = zero).

(** Source for [aer_fit_projected_mass]: blueprint ce:fit.
    The projected mass has a smooth replacement. The error
    is controlled by the horizontal block discrepancy in the
    original negative norm. *)
Theorem aer_fit_projected_mass a (H : base) A B :
  0 <= A -> 0 <= B -> W s a A ->
  (forall i j, W s (sub (mul (G i j) a) (H i j)) B) ->
  (forall i, E (t+1) z (fun k => \sum_(j<m) d j (H i j) k) zero) ->
  exists v, [ /\ 0 <= gain.1, W (T+2) v (gain.1*(A+2*(H0*cost B))) &
    forall w C1, W auxiliary w C1 -> mul w (sq z) = w ->
      W s (mul w (sub a v)) (C1*(2*(H0*cost B))) /\
      mul (sq (sq w)) (op1 v) = zero ].
Proof.
move=> ap bp ac delta station.
have top : s+n%:Z-2 <= T by rewrite order addrK.
have zb (r h : J) (i : 'I_m) : W T (Z r h i) eps.
  exact (aer_fit_wiener_order (le_refl _) ep (@aer_fit_wiener_zero R m _)).
have bal r : E t z (P null r) zero.
  rewrite aer_fit_empty_balance; exact (aer_fit_equal_refl _ (ex_intro _ _ (@aer_fit_wiener_zero R m _))).
have [v [pos vc local]] := @aer_fit_projected R m J G Z t T eps
  bottom ep gb db zb b z B0 C0 n top unit bb zc small off
  (lift a) (lift H) null (lift zero) A 0 B 0 ap bp (le_refl _)
  (fun _ => ac) (fun _ _ => @aer_fit_wiener_zero R m _) (fun _ => delta)
  (fun _ => @aer_fit_wiener_zero R m _) (fun _ => station) bal.
rewrite order add0r in vc.
exists (v ord0); split; [exact pos|exact (vc ord0)|].
move=> w C1 wc inside.
have [near eqn] := local w C1 wc inside.
rewrite add0r in near.
split; first exact (near ord0).
have same : v = lift (v ord0) by apply: funext=> i; rewrite [i]ord1.
by rewrite -(aer_fit_mass_equation (vc ord0)) -same; exact (eqn ord0).
Qed.
End FitProjectedMass.
