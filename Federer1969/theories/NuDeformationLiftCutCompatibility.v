(** Federer (1969), 4.2.26, pp. 427 and 431. Two integral
    sequences with summable modular differences have close
    actual restrictions at common regular positive levels. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentSliceFlatLength
  IntegralCurrentClassesUP IntegralCurrentInclusions AdmissibleDeformationUP
  FlatChainsModNuSize NuDeformationCutoffIntegral NuDeformationCutoffCauchy
  NuDeformationLiftInterleave NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLiftCutCompatibility.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables nu m : nat.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation intIn J :=
  (@is_integral_current_supported_in R h2 n Full hFull m J).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation Cauchy J := (@nu_deformation_cauchy R h2 n Full hFull nu J m).
Variable K CC : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation repr T hT :=
  (@integral_current_normal_supported R h2 n Full hFull K m T hT).1.1.1.
Local Notation cut T hT r :=
  (@nu_deformation_superlevel_cut R h2 n u hu m T (repr T hT) r).

(** Source for [cut_current_congruence]: Federer 4.2.26, p. 431,
    the corresponding modular cut limits agree. *)
Local Lemma cut_current_congruence (T S : C) (hT : intIn K T)
    (hS : intIn K S) r :
  T = S -> cut T hT r = cut S hS r.
Proof.
move=> e; rewrite /nu_deformation_superlevel_cut.
exact: current_measurable_restriction_congruence e.
Qed.

Variables Y Z : nat -> C.
Hypotheses (hY : forall i, intIn K (Y i)) (hZ : forall i, intIn K (Z i)).
Hypothesis hYsum : exists b : R, forall N,
  (\sum_(i < N) Fnu K (Y i.+1 - Y i) <= b%:E)%E.
Hypothesis hCross : exists b : R, forall N,
  (\sum_(i < N) Fnu K (Y i - Z i) <= b%:E)%E.

(** Source for [nu_deformation_lift_cuts_compare]:
    the common regular levels of Federer 4.2.26, p. 427,
    for approximants of two representatives of the same
    class, as used in the deformation on p. 431. *)
Theorem nu_deformation_lift_cuts_compare d :
  0 < d -> exists (r : R) (J : Index),
    0 < r /\ r < d /\
    (forall x, car J x -> car CC x /\ r / 2 <= u x) /\
    (forall i, intIn J (cut (Y i) (hY i) r) /\
      intIn J (cut (Z i) (hZ i) r)) /\
    Cauchy J (nu_deformation_interleave (fun i => cut (Y i) (hY i) r)
      (fun i => cut (Z i) (hZ i) r)) /\
    forall e : R, 0 < e -> exists N, forall i, (N <= i)%N ->
      (Fnu J (cut (Y i) (hY i) r - cut (Z i) (hZ i) r) < e%:E)%E.
Proof.
move=> hd.
pose W := nu_deformation_interleave Y Z.
have hW i : intIn K (W i).
  by rewrite /W /nu_deformation_interleave; case: ifP.
have [b hb] := hYsum; have [c hc] := hCross.
have hWsum : exists b : R, forall N,
    (\sum_(i < N) Fnu K (W i.+1 - W i) <= b%:E)%E.
  exists (c + (b + c)).
  exact: (@nu_deformation_interleaved_flat_sum R h2 n Full hFull nu m K
    Y Z b c hb hc).
have [r [J [hr [hrd [hJ [hIW hWC]]]]]] :=
  @nu_deformation_superlevel_cuts_cauchy R h2 n nu m K CC hKC
    u hu W hW hWsum d hd.
have eY i : cut (W i.*2) (hW i.*2) r = cut (Y i) (hY i) r.
  apply: cut_current_congruence; exact: nu_deformation_interleave_even.
have eZ i : cut (W i.*2.+1) (hW i.*2.+1) r = cut (Z i) (hZ i) r.
  apply: cut_current_congruence; exact: nu_deformation_interleave_odd.
exists r, J; split=> //; split=> //; split=> //; split.
  move=> i; split.
    by rewrite -eY; exact: hIW.
  by rewrite -eZ; exact: hIW.
split.
  have e : (fun k => cut (W k) (hW k) r) =
      nu_deformation_interleave (fun i => cut (Y i) (hY i) r)
        (fun i => cut (Z i) (hZ i) r).
    apply: funext=> k; rewrite /nu_deformation_interleave.
    by case: ifP=> hk; apply: cut_current_congruence;
      rewrite /W /nu_deformation_interleave hk.
  by rewrite -e.
move=> e he; have [N hN] := hWC e he.
exists N=> i hi.
have hDouble : (i <= i.*2)%N by rewrite -addnn leq_addr.
have hLeft := leq_trans hi hDouble.
have hRight := leq_trans hLeft (leqnSn i.*2).
rewrite -eY -eZ.
exact: hN _ _ hLeft hRight.
Qed.
End NuDeformationLiftCutCompatibility.
