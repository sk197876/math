(** OpenAI (2026), Lemma 7.1. The operator on the projected moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitSecondOrder FitEllipticMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitJacobi.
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


(** Source for [aer_fit_jacobi_source]: blueprint ce:fit.
    Only the first order term acts on other components. *)
Definition aer_fit_jacobi_source (r : J) (p : labels) :=
  if p is inr z then z.1.1 else r.

(** Source for [aer_fit_jacobi_first]: blueprint ce:fit.
    Use the first index on the unknown unless it has already
    been applied to the metric coefficient. *)
Definition aer_fit_jacobi_first (_ : J) (p : labels) : idx :=
  match p with
  | inl z => if z.2.2 then None else Some z.1.1
  | inr z => if z.2 then None else Some z.1.2.2
  end.

(** Source for [aer_fit_jacobi_second]: blueprint ce:fit.
    The second index acts on the unknown only in the terms
    of the double divergence. *)
Definition aer_fit_jacobi_second (_ : J) (p : labels) : idx :=
  if p is inl z then (if z.2.1 then None else Some z.1.2) else None.

Variables (G D : base) (Z : drift).

(** Source for [aer_fit_jacobi_coefficient]: blueprint ce:fit.
    Here [D] is the difference of the inverse metric [G]
    and the identity. The two flags record which derivatives
    in the product rule fall on the smooth factor. *)
Definition aer_fit_jacobi_coefficient (r : J) (p : labels) :=
  match p with
  | inl z =>
    part (if z.2.2 then Some z.1.1 else None)
      (part (if z.2.1 then Some z.1.2 else None) (D z.1.1 z.1.2))
  | inr z =>
    mul (Z r z.1.1 z.1.2.1)
      (part (if z.2 then Some z.1.2.2 else None) (G z.1.2.1 z.1.2.2))
  end.
Local Notation c := aer_fit_jacobi_coefficient.

(** Source for [aer_fit_jacobi]: blueprint ce:fit.
    Write the operator in the form required by the interior
    estimate. *)
Definition aer_fit_jacobi :=
  @aer_fit_elliptic R m J labels aer_fit_jacobi_source
    aer_fit_jacobi_first aer_fit_jacobi_second c.

(** Source for [aer_fit_jacobi_bound]: blueprint ce:fit.
    The perturbation is small if the metric defect is small
    through two more derivatives and the drift is small. *)
Theorem aer_fit_jacobi_bound t A :
  0 <= t -> 0 <= A ->
  (forall i j, W (t+1) (G i j) 2) ->
  (forall i j, W (t+2) (D i j) A) ->
  (forall r h i, W t (Z r h i) A) ->
  forall r p, W t (c r p) (2*A).
Proof.
move=> tp ap gb db zb r [p|p] /=.
- have le : A <= 2*A by rewrite mulr_natl mulr2n lerDl.
  exact (aer_fit_wiener_order (le_refl _) le (aer_fit_partial_pair _ _ (db _ _))).
rewrite mulrC; apply: (aer_fit_multiply_smooth tp (zb _ _ _)).
exact (aer_fit_partial_bound _ (gb _ _)).
Qed.

(** Source for [aer_fit_jacobi_divergence]: blueprint ce:fit.
    This expression keeps derivatives outside the products
    with the projected mass and height. *)
Definition aer_fit_jacobi_divergence (a : field) (r : J) (k : L) :=
  lap (a r) k +
    ((\sum_(i<m) \sum_(j<m) d i (d j (mul (D i j) (a r))) k) +
    (\sum_h \sum_(i<m) \sum_(j<m)
      mul (Z r h i) (d j (mul (G i j) (a h))) k)).
End FitJacobi.
