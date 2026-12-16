(** OpenAI (2026), Lemma 7.1. The divergence form of the moment equation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitSecondOrder FitEllipticMap FitJacobi FitJacobiExpansion
  FitResolvent FitPrincipal FitCommuting.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMomentOperator.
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
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation part := (@aer_fit_partial R m).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Local Notation cst := (@aer_fit_constant R m).
Local Notation sub a b := (fun k => a k-b k).


(** Source for [aer_fit_coefficient_subtract]: blueprint ce:fit.
    Subtract smooth coefficients before multiplying a
    distribution. *)
Lemma aer_fit_coefficient_subtract t a b u A B U :
  W `|t| a A -> W `|t| b B -> W t u U ->
  mul (sub a b) u = sub (mul a u) (mul b u).
Proof.
move=> ac bc uc; apply: funext=> k.
have one := aer_fit_multiply_sum k ac uc.
have two := aer_fit_multiply_sum k bc uc.
have both := aer_fit_multiply_sum k (aer_fit_wiener_subtract ac bc) uc.
have same : (fun i => (a i-b i)*u (k-i)) =
    (fun i => a i*u (k-i)-b i*u (k-i)) by apply: funext=> i; rewrite mulrBl.
rewrite same in both.
exact (aer_fit_sum_unique gn both (aer_fit_sum_subtract gn one two)).
Qed.

(** Source for [aer_fit_differentiate_subtract]: blueprint ce:fit.
    Differentiation commutes with subtraction at every order. *)
Lemma aer_fit_differentiate_subtract i a b :
  d i (sub a b) = sub (d i a) (d i b).
Proof. by apply: funext=> k; rewrite /d mulrBr. Qed.

(** Source for [aer_fit_differentiate_sum]: blueprint ce:fit.
    A finite contraction may be differentiated term by term. *)
Lemma aer_fit_differentiate_sum (I : finType) i (a : I -> coeff) :
  d i (fun k => \sum_j a j k) = (fun k => \sum_j d i (a j) k).
Proof. by apply: funext=> k; rewrite /d mulr_sumr. Qed.

Variables (G : base) (Z : drift).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation op0 := (@aer_fit_jacobi R m J G D Z).
Local Notation div0 := (@aer_fit_jacobi_divergence R m J G D Z).

(** Source for [aer_fit_moment_flux]: blueprint ce:fit.
    A row of the inverse metric acts on the projected
    distribution before taking the divergence. *)
Definition aer_fit_moment_flux (u : coeff) (i : 'I_m) (k : L) :=
  \sum_(j<m) d j (mul (G i j) u) k.
Local Notation flux := aer_fit_moment_flux.

Variables (t : int) (a : field) (A B H K : R).
Hypotheses (ab : S (t+2) a A)
  (gb : forall i j, W (`|t|+2) (G i j) B)
  (db : forall i j, W (`|t|+2) (D i j) H)
  (zb : forall r h i, W `|t| (Z r h i) K).

(** Source for [aer_fit_moment_laplacian]: blueprint ce:fit.
    Adding the Laplacian restores the diagonal of the inverse
    metric in the double divergence. *)
Lemma aer_fit_moment_laplacian r k :
  lap (a r) k+(\sum_(i<m) \sum_(j<m) d i (d j (mul (D i j) (a r))) k) =
  \sum_(i<m) d i (flux (a r) i) k.
Proof.
have low : `|t+2| <= `|t|+2 by have := ler_normD t 2; rewrite [ `|2:int|]ger0_norm.
rewrite /lap -big_split /=; apply: eq_bigr=> i _.
rewrite /flux aer_fit_differentiate_sum.
have diag : (\sum_(j<m) (i == j)%:R*d i (d j (a r)) k) = d i (d i (a r)) k.
  rewrite (bigD1 i) //= eqxx mul1r big1 /= ?addr0 //.
  by move=> j ne; rewrite eq_sym (negPf ne) mul0r.
rewrite -diag -big_split /=; apply: eq_bigr=> j _.
have one := aer_fit_wiener_order low (le_refl _) (gb i j).
have two := @aer_fit_constant_bound R m (i == j)%:R `|t+2|.
rewrite (aer_fit_coefficient_subtract one two (ab r)) aer_fit_multiply_constant.
by rewrite !aer_fit_differentiate_subtract !aer_fit_differentiate_scale addrC subrK.
Qed.

(** Source for [aer_fit_moment_operator]: blueprint ce:fit.
    Both terms use the same flux. In the mass equation
    the drift is zero. *)
Theorem aer_fit_moment_operator r k :
  op0 a r k = (\sum_(i<m) d i (flux (a r) i) k)+
    (\sum_h \sum_(i<m) mul (Z r h i) (flux (a h) i) k).
Proof.
have down : `|t|+1 <= `|t|+2 by rewrite lerD2l.
have gb1 i j := aer_fit_wiener_order down (le_refl _) (gb i j).
rewrite (@aer_fit_jacobi_expansion R m J G D Z t a A B H K ab gb1 db zb).
rewrite /div0 addrA aer_fit_moment_laplacian.
congr (_+_); apply: eq_bigr=> h _; apply: eq_bigr=> i _.
have low : `|t+1| <= `|t|+1 by have := ler_normD t 1; rewrite normr1.
have ac : W (t+1) (a h) A.
  apply: (aer_fit_wiener_order _ (le_refl _) (ab h)); by rewrite lerD2l.
have each j : W t (d j (mul (G i j) (a h))) (B*A).
  apply: aer_fit_differentiation_bound.
  exact (aer_fit_multiply_bound (aer_fit_wiener_order low (le_refl _) (gb1 i j)) ac).
by rewrite /flux (@aer_fit_multiply_finite R m [the finType of 'I_m]
  (fun j => d j (mul (G i j) (a h))) (fun _ => B*A) t _ K (zb r h i) each).
Qed.
End FitMomentOperator.
