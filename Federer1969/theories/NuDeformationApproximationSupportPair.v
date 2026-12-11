(** Federer (1969), 4.2.26, pp. 429 and 431. Paired integral
    approximants with shrinking supports and a summable flat
    error between their boundaries and the boundary approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentBoundarySupport IntegralCurrentClassesUP
  LipschitzNeighbourhoodRetractUP
  FlatChainsModNuSize FlatChainsModNuBoundary FlatChainsModNuCongruence
  FlatChainsModNuMass
  BoundaryRectifiabilityLocalReplacement IntegralClosureBall
  NuDeformationApproximationSupportTube
  NuDeformationApproximationSupportSequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationApproximationSupportPair.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable nu : nat.
Local Notation CT k := (@current_space R h2 n U hU k).
Local Notation IF k := (@is_integral_flat_current R h2 n U hU k).
Local Notation spt k := (@current_support R h2 n U hU k).
Local Notation Fnu E k := (@nu_flat_size R h2 n U hU E nu k).
Local Notation bd k := (@current_boundary R h2 n k U hU).
Local Notation Approx E k :=
  (@nu_deformation_shrinking_approximation R h2 n U hU nu k E).
Local Notation q := (@nu_deformation_approximation_error R).
Variable E : smooth_compact_set hNX U.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R XT U
  (smooth_compact_carrier E).
Variable j : nat.
Variable T : CT j.+1.
Hypothesis hT : IF j.+1 T.
Hypothesis hTE : forall x, spt j.+1 T x ->
  norm_domain_interior NX (smooth_compact_carrier E) x.

(** Source for [nu_deformation_paired_support_approximating_sequences]:
    Federer 4.2.26, p. 429, the two approximating sequences of the
    current and its boundary, together with the summability of
    the flat error between them. The shrinking support conditions
    use the neighbourhood representative of p. 425 and prepare
    the deformation theorem modulo nu on p. 431. *)
Theorem nu_deformation_paired_support_approximating_sequences :
  exists (Rs : nat -> CT j.+1) (Qs : nat -> CT j),
    Approx E j.+1 T Rs /\ Approx E j (bd j T) Qs /\
    (forall i, (Fnu E j (Qs i - bd j (Rs i)) <= (q i + q i)%:E)%E) /\
    (forall N, (\sum_(i < N) Fnu E j (Qs i - bd j (Rs i)) <= 1%:E)%E).
Proof.
have hBd : IF j (bd j T) := nu_global_boundary_integral_flat hT.
have hBdE x : spt j (bd j T) x ->
    norm_domain_interior NX (smooth_compact_carrier E) x.
  move=> hx; apply: hTE.
  exact: (current_boundary_support_subset (T:=T)) hx.
have [Rs hRs] := @nu_deformation_support_approximating_sequence
  R h2 n U hU nu j.+1 E hRet T hT hTE.
have [Qs hQs] := @nu_deformation_support_approximating_sequence
  R h2 n U hU nu j E hRet (bd j T) hBd hBdE.
have hCross i : (Fnu E j (Qs i - bd j (Rs i)) <= (q i + q i)%:E)%E.
  have -> : Qs i - bd j (Rs i) = (Qs i - bd j T) + bd j (T - Rs i).
    by rewrite raddfB addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu E j _ _) _.
  have hb := @federer_4_2_26_boundary_bound R h2 n U hU E nu j (T - Rs i).
  have eF : Fnu E j.+1 (T - Rs i) = Fnu E j.+1 (Rs i - T) by
    rewrite -[T - Rs i]opprB (@nu_flat_size_opp R h2 n U hU E nu j.+1).
  rewrite eF in hb.
  rewrite EFinD; exact: leeD (hQs.2.2.1 i) (le_trans hb (hRs.2.2.1 i)).
exists Rs, Qs; split; first exact hRs.
split; first exact hQs.
split; first exact hCross.
move=> N.
have hSum : (\sum_(i < N) Fnu E j (Qs i - bd j (Rs i)) <=
    \sum_(i < N) (q i + q i)%:E)%E.
  by apply: lee_sum => i _; exact: hCross.
apply: le_trans hSum _.
by rewrite sumEFin lee_fin; exact: nu_deformation_approximation_error_sum.
Qed.
End NuDeformationApproximationSupportPair.

Section NuDeformationApproximationSupportBall.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation CT k := (@current_space R h2 n Full hFull k).
Local Notation IF k := (@is_integral_flat_current R h2 n Full hFull k).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation Ball c := (@closed_ball_index R n (0 : X) c).
Local Notation Fnu E k := (@nu_flat_size R h2 n Full hFull E nu k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation Approx E k :=
  (@nu_deformation_shrinking_approximation R h2 n Full hFull nu k E).
Local Notation q := (@nu_deformation_approximation_error R).

(** Source for [nu_deformation_support_approximation_ball]:
    the sequence of Federer 4.2.26, p. 426 in one closed ball
    of the Euclidean space, with shrinking support as required
    in the deformation on p. 431. This applies also in degree zero. *)
Theorem nu_deformation_support_approximation_ball m (T : CT m) :
  IF m T -> exists c : R, 0 < c /\
    (forall x, spt m T x ->
      norm_domain_interior NX (smooth_compact_carrier (Ball c)) x) /\
    exists Ps : nat -> CT m, Approx (Ball c) m T Ps.
Proof.
move=> hT.
have [c [hc hTE]] := @nu_deformation_support_ball R h2 n m T hT.
exists c; split; first exact hc.
split; first exact hTE.
exact: (@nu_deformation_support_approximating_sequence
  R h2 n Full hFull nu m (Ball c)
  (@integral_closure_ball_retract R n 0 c (ltW hc)) T hT hTE).
Qed.

(** Source for [nu_deformation_paired_support_approximation_ball]:
    the two sequences of Federer 4.2.26, p. 429 in a common
    compact Euclidean ball with shrinking ordinary supports near
    the modular supports, for the deformation on p. 431. *)
Theorem nu_deformation_paired_support_approximation_ball j (T : CT j.+1) :
  IF j.+1 T -> exists c : R, 0 < c /\
    (forall x, spt j.+1 T x ->
      norm_domain_interior NX (smooth_compact_carrier (Ball c)) x) /\
    exists (Rs : nat -> CT j.+1) (Qs : nat -> CT j),
      Approx (Ball c) j.+1 T Rs /\ Approx (Ball c) j (bd j T) Qs /\
      (forall i,
        (Fnu (Ball c) j (Qs i - bd j (Rs i)) <= (q i + q i)%:E)%E) /\
      (forall N,
        (\sum_(i < N) Fnu (Ball c) j (Qs i - bd j (Rs i)) <= 1%:E)%E).
Proof.
move=> hT.
have [c [hc hTE]] := @nu_deformation_support_ball R h2 n j.+1 T hT.
exists c; split; first exact hc.
split; first exact hTE.
exact: (@nu_deformation_paired_support_approximating_sequences
  R h2 n Full hFull nu (Ball c)
  (@integral_closure_ball_retract R n 0 c (ltW hc)) j T hT hTE).
Qed.
End NuDeformationApproximationSupportBall.
