(** Federer (1969), 4.2.26, pp. 427 and 431. Interleave the
    ordinary approximants of two congruent representatives to
    use one family of regular positive cuts for both sequences. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness
  SmoothCompactSet CurrentSpaces FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_interleave]: the paired sequences
    of Federer 4.2.26, p. 427, indexed together for the common
    regular-level argument in the deformation on p. 431. *)
Definition nu_deformation_interleave (A : Type) (Y Z : nat -> A) i :=
  if odd i then Z i./2 else Y i./2.

(** Source for [nu_deformation_interleave_even]: the first
    sequence at the common regular levels of Federer 4.2.26,
    pp. 427 and 431. *)
Lemma nu_deformation_interleave_even (A : Type) (Y Z : nat -> A) i :
  nu_deformation_interleave Y Z i.*2 = Y i.
Proof. by rewrite /nu_deformation_interleave odd_double doubleK. Qed.

(** Source for [nu_deformation_interleave_odd]: the second
    sequence at the common regular levels of Federer 4.2.26,
    pp. 427 and 431. *)
Lemma nu_deformation_interleave_odd (A : Type) (Y Z : nat -> A) i :
  nu_deformation_interleave Y Z i.*2.+1 = Z i.
Proof.
rewrite /nu_deformation_interleave oddS odd_double /=.
by rewrite uphalf_double.
Qed.

Section NuDeformationLiftInterleave.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Fnu := (@nu_flat_size R h2 n U hU K nu m).

(** Source for [interleave_prefix]: Federer 4.2.26, p. 431,
    evaluate the finite even-odd interleaving sum. *)
Local Lemma interleave_prefix (v : nat -> \bar R) N :
  (\sum_(i < N.*2) v i = \sum_(i < N) (v i.*2 + v i.*2.+1))%E.
Proof.
elim: N => [|N ih]; first by rewrite !big_ord0.
by rewrite doubleS !big_ord_recr /= ih addeA.
Qed.

(** Source for [nu_deformation_interleaved_flat_sum]:
    the two sequences at the common regular levels satisfy
    the summable flat increment requirement of Federer
    4.2.26, p. 427. Use the same compact factor for all terms. *)
Lemma nu_deformation_interleaved_flat_sum (Y Z : nat -> C) b c :
  (forall N, (\sum_(i < N) Fnu (Y i.+1 - Y i) <= b%:E)%E) ->
  (forall N, (\sum_(i < N) Fnu (Y i - Z i) <= c%:E)%E) ->
  forall N,
    let W := nu_deformation_interleave Y Z in
    (\sum_(i < N) Fnu (W i.+1 - W i) <= (c + (b + c))%:E)%E.
Proof.
move=> hY hCross N /=.
pose W := nu_deformation_interleave Y Z.
pose a i := Fnu (W i.+1 - W i).
have hN : (N <= N.*2)%N by rewrite -addnn leq_addr.
have h0 i : (0 <= a i)%E :=
  @nu_flat_size_nonnegative R h2 n U hU K nu m (W i.+1 - W i).
apply: le_trans (@lee_sum_nneg_ord R a xpredT (fun i _ => h0 i)
  N N.*2 hN) _.
rewrite interleave_prefix; apply: le_trans _ _.
  apply: lee_sum => i _.
  rewrite /a /W -[i.*2.+2]doubleS !nu_deformation_interleave_even
    !nu_deformation_interleave_odd.
  have e : Fnu (Z i - Y i) = Fnu (Y i - Z i).
    by rewrite -[Z i - Y i]opprB nu_flat_size_opp.
  rewrite e; apply: leeD (lexx _) _.
  have -> : Y i.+1 - Z i = (Y i.+1 - Y i) + (Y i - Z i).
    by rewrite addrA subrK.
  exact: nu_flat_size_add_any.
rewrite !big_split !EFinD.
exact: leeD (hCross N) (leeD (hY N) (hCross N)).
Qed.
End NuDeformationLiftInterleave.
