(** Federer (1969), 4.2.26, pp. 427 and 431. Limit mass bounds
    for sequences in a fixed compact factor with its modular
    flat metric. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  SmoothCompactSet CurrentSpaces CurrentMassSealed
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  ExtendedRealOrderTopology FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuSublevelLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationLimitMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables nu m : nat.
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation IFIn E := (@is_integral_flat_current_supported_in R h2 n U hU
  m E).
Local Notation Rect E := (@is_rectifiable_current_supported_in R h2 n m U hU
  E).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation Mnu := (@nu_mass R h2 n U hU nu m).
Local Notation Fnu E := (@nu_flat_size R h2 n U hU E nu m).
Variable CC : smooth_compact_set hNX U.
Variable W : CT.
Variable Y : nat -> CT.
Hypothesis hW : IFIn CC W.
Hypothesis hLim : forall e : R, 0 < e -> exists N : nat, forall i,
  (N <= i)%N -> (Fnu CC (W - Y i) < e%:E)%E.

(** Source for [nu_deformation_limit_mass_from_bounds]: a limsup
    upper bound and the eventual strict lower bounds from lower
    semicontinuity bound the modular mass of the limit, in the
    form needed in Federer 4.2.26, pp. 427 and 431. *)
Local Lemma nu_deformation_limit_mass_from_bounds (v : nat -> \bar R) c :
  (forall t, (t < Mnu W)%E ->
    exists N, forall i, (N <= i)%N -> (t < v i)%E) ->
  (forall t, (c < t)%E -> exists N, forall i, (N <= i)%N -> (v i <= t)%E) ->
  (Mnu W <= c)%E.
Proof.
move=> hLow hUp; rewrite leNgt; apply/negP=> hlt.
have [q [hq hqW]] := @extended_rationals_order_dense R c (Mnu W) hlt.
have [i hi] := hLow _ hqW.
have [j hj] := hUp _ hq.
have hLow' := hi (maxn i j) (leq_maxl _ _).
have hUp' := hj (maxn i j) (leq_maxr _ _).
by move: hLow'; rewrite ltNge hUp'.
Qed.

(** Source for [nu_deformation_limit_modular_mass_le]: lower
    semicontinuity on a fixed compact factor in Federer 4.2.26,
    p. 427, gives the limsup mass bound for the limits in the
    deformation on p. 431. *)
Theorem nu_deformation_limit_modular_mass_le c :
  (forall i, IFIn CC (Y i)) ->
  (forall t, (c < t)%E ->
    exists N, forall i, (N <= i)%N -> (Mnu (Y i) <= t)%E) ->
  (Mnu W <= c)%E.
Proof.
move=> hY hUp.
apply: (nu_deformation_limit_mass_from_bounds (v:=fun i => Mnu (Y i))) hUp.
move=> t ht.
have [e [he hNear]] := @federer_4_2_26_mass_lower_semicontinuous
  R h2 n U hU nu CC m W t hW ht.
have [N hN] := @hLim e he; exists N => i hi.
apply: hNear (hY i) _.
by rewrite -[Y i - W]opprB nu_flat_size_opp; exact: hN.
Qed.

(** Source for [nu_deformation_limit_rectifiable_mass_le]: the
    bound by ordinary masses of rectifiable approximants is
    the limit inequality of Federer 4.2.26, p. 427, used for
    the estimates of the modular deformation on p. 431. *)
Theorem nu_deformation_limit_rectifiable_mass_le c :
  (forall i, Rect CC (Y i)) ->
  (forall t, (c < t)%E ->
    exists N, forall i, (N <= i)%N -> (M (Y i) <= t)%E) ->
  (Mnu W <= c)%E.
Proof.
move=> hY hUp.
apply: (nu_deformation_limit_mass_from_bounds (v:=fun i => M (Y i))) hUp.
apply: (@nu_mass_liminf_lower R h2 n U hU nu CC m W Y hW hY).
move=> e he; have [N hN] := @hLim e he.
exists N => i hi.
by rewrite -[Y i - W]opprB nu_flat_size_opp; exact: hN.
Qed.
End NuDeformationLimitMass.
