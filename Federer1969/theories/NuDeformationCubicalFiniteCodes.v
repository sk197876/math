(** Federer (1969), 4.2.26, p. 431. Each integer cubical coefficient
    has a finite code determining its balanced residue. A sequence
    in a finite code space has a code occurring beyond every index. *)
From mathcomp Require Import all_boot all_order all_algebra div boolp reals lra.
From Federer Require Import NuRepresentativeBalance
  NuRepresentativeSignedBalance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [nu_deformation_cubical_coefficient_code]: the signed
    remainder data of the balancing on p. 430 of Federer 4.2.26,
    used for the finite cubical class set on p. 431. *)
Definition nu_deformation_cubical_coefficient_code nu (hNu : (0 < nu)%N)
    (c : int) : bool * 'I_nu :=
  ((if c is Posz _ then true else false),
    Ordinal (@ltn_pmod (absz c) nu hNu)).

(** Source for [nu_deformation_cubical_code_residue]: a code determines
    the balanced signed residue in Federer 4.2.26, p. 430. The sign
    distinguishes the two choices at an even modulus tie. *)
Lemma nu_deformation_cubical_code_residue nu (hNu : (0 < nu)%N) (a b : int) :
  @nu_deformation_cubical_coefficient_code nu hNu a =
    @nu_deformation_cubical_coefficient_code nu hNu b ->
  nu_signed_residue nu a = nu_signed_residue nu b.
Proof.
move=> h.
have hs := congr1 fst h.
have hr := congr1 (fun c : bool * 'I_nu => val c.2) h.
rewrite /nu_deformation_cubical_coefficient_code /= in hs hr.
clear h.
case: a b hs hr => [a|a] [b|b] //= => _ hr.
- change (nu_balanced_residue nu a = nu_balanced_residue nu b).
  by rewrite /nu_balanced_residue hr.
change (- nu_balanced_residue nu a.+1 = - nu_balanced_residue nu b.+1).
by rewrite /nu_balanced_residue hr.
Qed.

(** Source for [nu_deformation_cubical_code_difference]: two coded
    coefficients agreeing modulo nu differ by nu times the difference
    of their actual integer quotients. This supports 4.2.26, p. 431. *)
Lemma nu_deformation_cubical_code_difference (R : realType) nu
    (hNu : (0 < nu)%N) (a b : int) :
  @nu_deformation_cubical_coefficient_code nu hNu a =
    @nu_deformation_cubical_coefficient_code nu hNu b ->
  ((a%:~R : R) - b%:~R) = nu%:R *
    ((nu_signed_quotient nu a - nu_signed_quotient nu b)%R)%:~R.
Proof.
move=> h.
have eR := @nu_deformation_cubical_code_residue nu hNu a b h.
have hA := (@nu_signed_balance_laws R nu hNu a).1.
have hB := (@nu_signed_balance_laws R nu hNu b).1.
rewrite eR in hA.
rewrite intrB mulrBr; lra.
Qed.

(** Source for [nu_deformation_finite_code_tail_recurrent]: for the
    finite-cell limit in Federer 4.2.26, p. 431, every sufficiently
    late term has a code occurring beyond every index. Use one
    largest cutoff for all codes that eventually disappear. *)
Lemma nu_deformation_finite_code_tail_recurrent (T : finType) (f : nat -> T) :
  exists N : nat, forall i, (N <= i)%N ->
    forall L : nat, exists j, (L <= j)%N /\ f j = f i.
Proof.
pose recurrent a := forall L : nat, exists j, (L <= j)%N /\ f j = a.
have hCut a : exists N : nat, recurrent a \/
    (forall i, (N <= i)%N -> f i <> a).
  case: (pselect (recurrent a))=> [hA|hA].
    by exists 0%N; left.
  suff [N hN] : exists N : nat, forall i, (N <= i)%N -> f i <> a.
    by exists N; right.
  apply: contrapT=> hInf; apply: hA=> L.
  apply: contrapT=> hL; apply: hInf.
  exists L=> i hi he; apply: hL; by exists i.
have [B hB] := choice hCut.
pose N := (\max_a B a)%N.
exists N=> i hi.
have [hA|hNo] := hB (f i); first exact: hA.
have hN : (B (f i) <= N)%N := leq_bigmax (F := B) (f i).
exfalso; exact: hNo i (leq_trans hN hi) erefl.
Qed.
