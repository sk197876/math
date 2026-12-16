(** OpenAI (2026), Lemma 7.1. Inverting a small matrix perturbation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitIteration.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMatrixInverse.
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
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation cst := (@aer_fit_constant R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation matrix p q := ('I_p -> 'I_q -> coeff).
Local Notation plus a b := (fun i j k => a i j k+b i j k).
Local Notation sub a b := (fun i j k => a i j k-b i j k).
Local Notation tr a := (fun i j => a j i).
Local Notation MB := (@aer_fit_matrix_bound R m).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation mm := (@aer_fit_matrix_product R m).
Local Notation Id := (@aer_fit_matrix_unit R m).
Local Notation J := ('I_m * 'I_m)%type.
Local Notation field := (J -> coeff).
Local Notation mat a := (fun (i j : 'I_m) => a (i,j)).
Local Notation null := (fun _ : J => zero).
Variables (t : int) (a : matrix m m) (A : R).
Local Notation S := (@aer_fit_system R m J t).
Local Notation diff a b := (fun j k => a j k-b j k).
Hypotheses (tp : 0 <= t) (ac : MB t a A)
  (small : m%:R*A <= 1/2).


(** Source for [aer_fit_matrix_iteration]: blueprint eq:ce:inverse.
    Iterate the identity G=I-aG for the inverse of I+a. *)
Definition aer_fit_matrix_iteration (f : field) (i : J) k :=
  Id i.1 i.2 k-mm a (mat f) i.1 i.2 k.
Local Notation T := aer_fit_matrix_iteration.

(** Source for [aer_fit_matrix_contraction]: blueprint eq:ce:inverse.
    The hypothesis controls the sum over the common matrix
    dimension. *)
Lemma aer_fit_matrix_contraction f g M :
  S f 2 -> S g 2 -> S (diff f g) M ->
  S (diff (T f) (T g)) (M/2).
Proof.
move=> fc gc dist [i j].
have smooth h : W `|t| (a i h) A by rewrite (ger0_norm tp); exact (ac _ _).
have eqn : (fun k => T f (i,j) k-T g (i,j) k) =
    (fun k => -(mm a (mat (diff f g)) i j k)).
  apply: funext=> k; rewrite /T /= /mm.
  have cancel (u v w : C) : u-v-(u-w) = -(v-w) by ring.
  rewrite cancel -sumrB.
  apply: congr1; apply: eq_bigr=> h _.
  by rewrite (aer_fit_multiply_subtract (smooth h) (fc (h,j)) (gc (h,j))).
have gd : MB t (mat (diff f g)) M by move=> h z; exact (dist (h,z)).
have bound := @aer_fit_matrix_product_bound R m t tp m m m _ _ A M ac gd i j.
have mp := aer_fit_wiener_nonnegative (dist (i,j)).
have cap : m%:R*(A*M) <= M/2.
  have le := ler_wpM2r mp small.
  by rewrite mulrA; move: le; rewrite [1/2*M]mulrC div1r.
rewrite eqn; exact (aer_fit_wiener_order (le_refl _) cap (aer_fit_wiener_negate bound)).
Qed.

(** Source for [aer_fit_matrix_inverse_exists]: blueprint eq:ce:inverse.
    The Neumann series has component bounds two, independent
    of the order. The equation controls the difference from
    the identity by the size of the perturbation. *)
Theorem aer_fit_matrix_inverse_exists :
  exists G : matrix m m, [ /\ MB t G 2,
    MB t (sub G (@Id m)) (m%:R*(A*2)) &
    G = sub (@Id m) (mm a G) ].
Proof.
have initial : S (T null) (2/2).
  move=> [i j].
  have eqn : T null (i,j) = Id i j.
    apply: funext=> k; rewrite /T /= /mm big1 ?subr0 //.
    move=> h _.
    have hi : W `|t| (a i h) A by rewrite (ger0_norm tp); exact (ac _ _).
    by rewrite (@aer_fit_multiply_zero R m t _ _ hi).
  rewrite eqn divff ?pnatr_eq0 //; exact (@aer_fit_matrix_unit_bound R m t m i j).
have [f [fc fixed]] := @aer_fit_fixed_point R m J t T 2 (ler0n R 2)
  initial aer_fit_matrix_contraction.
pose G := mat f.
have gc : MB t G 2 by move=> i j; exact (fc (i,j)).
have eqn : G = sub (@Id m) (mm a G).
  apply: funext=> i; apply: funext=> j.
  exact (esym (congr1 (fun F => F (i,j)) fixed)).
exists G; split=> // i j.
have same : (fun k => G i j k-Id i j k) = (fun k => -(mm a G i j k)).
  apply: funext=> k.
  have entry := congr1 (fun F => F i j k) eqn.
  by rewrite entry addrAC subrr add0r.
rewrite same; exact (aer_fit_wiener_negate
  (@aer_fit_matrix_product_bound R m t tp m m m _ _ A 2 ac gc i j)).
Qed.
End FitMatrixInverse.
