(** OpenAI (2026), Lemma 7.1. The two smooth replacements of the projected fields *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProjectedPair.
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


(** Source for [aer_fit_pair_cost]: blueprint eq:ce:moment.
    The two pairs give the strong and weak bounds for the
    mass and for the displacement respectively. The amplitude
    has been factored out. *)
Definition aer_fit_pair_cost :=
  ((gain single*(A+massPrice A), massPrice A),
   (gain labels*(A+heightPrice A), heightPrice A)).
Local Notation sizes := aer_fit_pair_cost.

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

(** Source for [aer_fit_pair_price]: blueprint eq:ce:moment.
    Both error constants are nonnegative. *)
Lemma aer_fit_pair_price : 0 <= massPrice A /\ 0 <= heightPrice A.
Proof.
have hp : 0 <= H0.
  by rewrite addr_ge0 ?ler01 // mulr_ge0 ?sqr_ge0 // addr_ge0 ?ler01.
have mp := ler0n R m.
have bound (I : finType) : 0 <= cost I A
  by exact (addr_ge0 (mulr_ge0 mp (mulr_ge0 mp ap))
    (mulr_ge0 (ler0n R _) (mulr_ge0 mp (mulr_ge0 ep (mulr_ge0 mp ap))))).
split.
- exact (mulr_ge0 (ler0n R 2) (mulr_ge0 hp (bound J1))).
exact (mulr_ge0 (ler0n R 2) (mulr_ge0 hp (addr_ge0 ap (bound J)))).
Qed.

(** Source for [aer_fit_pair_density]: blueprint eq:ce:moment.
    The scalar equation gives a smooth replacement for
    the mass to first order in the amplitude. *)
Lemma aer_fit_pair_density :
  exists v, W (T+2) v sizes.1.1 /\
    forall eta C1, W auxiliary eta C1 -> mul eta (sq z) = eta ->
      W s (mul eta (sub u v)) (C1*sizes.1.2*a) /\
      mul (sq (sq eta)) (op1 v) = zero.
Proof.
have [a0 a1] := andP amp.
have [ac _ metric _ _ _ stationary _ _] := main.
have bot : `|t+2|+2 <= T by rewrite subrK.
have top : t+2+n%:Z = T+2 by rewrite subrK.
have cut : W (`|t+2|+n%:Z+4) z C0 by rewrite subrK.
have ac0 : W (t+2) u A by rewrite subrK.
have bc i j : W (t+2) (sub (mul (G i j) u) (hor i j)) (A*a)
  by rewrite subrK; exact (metric i j).
have eqn i : E (t+1) z (fun k => \sum_(j<m) d j (hor i j) k) zero
  by rewrite (_ : t+1 = s-1); [exact (stationary i)|ring].
have [v [gp vc local]] := @aer_fit_projected_mass R m G t T eps bot ep gb db
  b z B0 C0 n top unit bb cut small1 off u hor A (A*a) ap (mulr_ge0 ap a0) ac0 bc eqn.
have same : massPrice (A*a) = massPrice A*a by ring.
rewrite same in vc.
have le : massPrice A*a <= massPrice A
  by apply: le_trans (ler_wpM2l aer_fit_pair_price.1 a1) _; rewrite mulr1.
exists v; split.
- exact (aer_fit_wiener_order (le_refl _) (ler_wpM2l gp (lerD (le_refl _) le)) vc).
rewrite subrK same in local.
move=> eta C1 ec ez; rewrite -mulrA.
exact (local eta C1 ec ez).
Qed.

(** Source for [aer_fit_pair_height]: blueprint eq:ce:moment.
    In the vector equation both errors contain two powers
    of the amplitude. *)
Lemma aer_fit_pair_height :
  exists v, S (T+2) v (sizes.2.1*a) /\
    forall eta C1, W auxiliary eta C1 -> mul eta (sq z) = eta ->
      S s (restrict eta (fun r => sub (U r) (v r))) (C1*sizes.2.2*a^+2) /\
      forall r, mul (sq (sq eta)) (op0 v r) = zero.
Proof.
have [a0 a1] := andP amp.
have [_ upper _ nc tc qc _ moment balance] := main.
have bot : `|t+2|+2 <= T by rewrite subrK.
have top : t+2+n%:Z-2 <= T by rewrite subrK order addrK.
have cut : W (`|t+2|+n%:Z+4) z C0 by rewrite subrK.
have eqn : t+1 = s-1 by ring.
have uc : S (t+2) U (A*a) by rewrite subrK.
have bd r i : W (t+1) (normal r i) (A*a) by rewrite eqn; exact (nc r i).
have ten r i j : W (t+2) (sub (mul (G i j) (U r)) (firstMom r i j)) (A*a^+2)
  by rewrite subrK; exact (tc r i j).
have local0 r i : E (t+1) z (div0 firstMom r i) (normal r i)
  by rewrite eqn; exact (moment r i).
have pos := mulr_ge0 ap (sqr_ge0 a).
have [v [gp vc local]] := @aer_fit_projected R m J G Z t T eps bot ep gb db zb
  b z B0 C0 n top unit bb cut small off U firstMom normal defect (A*a) (A*a)
  (A*a^+2) (A*a^+2) (mulr_ge0 ap a0) pos pos uc bd ten qc local0 balance.
have same : heightPrice (A*a^+2) = heightPrice A*a^+2 by ring.
rewrite subrK order same in vc.
have one : a^+2 <= a
  by rewrite expr2; apply: le_trans (ler_wpM2l a0 a1) _; rewrite mulr1.
have le := ler_wpM2l aer_fit_pair_price.2 one.
have goal : gain labels*(A*a+heightPrice A*a^+2) <= sizes.2.1*a.
  apply: le_trans (ler_wpM2l gp (lerD (le_refl _) le)) _.
  by rewrite /sizes /= -mulrDl mulrA.
exists v; split.
- by move=> r; exact (aer_fit_wiener_order (le_refl _) goal (vc r)).
rewrite subrK same in local.
move=> eta C1 ec ez; rewrite -mulrA.
exact (local eta C1 ec ez).
Qed.
End FitProjectedPair.
