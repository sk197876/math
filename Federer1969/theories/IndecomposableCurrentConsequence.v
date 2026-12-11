(** Federer (1969), 4.2.25, p. 421: the consequence of the
    observation.

    Printed text.  "Our observation has the following consequence:
      If T in I_(m,K)(R^n), K is convex and script-F_K(T) >
      c N(T) eps^(1/m), then there exists no sequence of currents
      R_i in I_(m,K)(R^n) such that
        T = sum_(i=1)^oo R_i,  N(T) = sum_(i=1)^oo N(R_i),
        N(R_i) <= eps for all i."
    Federer gives no proof.  Proof formalised here.  Let eps < 1.  By
    the observation, script-F_K(R_i) <= c N(R_i)^((m+1)/m)
    <= c N(R_i) eps^(1/m).  With S_k = sum_(i<k) R_i, script-F_K is
    subadditive (4.1.24, p. 382) and bounded by M on R_(m,K)(R^n), so
      script-F_K(T) <= sum_(i<k) script-F_K(R_i) + M(T - S_k)
                    <= c eps^(1/m) N(T) + M(T - S_k).
    By the lower semicontinuity of M under weak convergence (4.1.7,
    p. 358), M(T - S_k) <= sum_(i>=k) N(R_i), which tends to 0.  If
    eps >= 1, then script-F_K(T) <= M(T) <= N(T) <= c N(T) eps^(1/m),
    since c >= 1 for n >= 1; for n = 0 every current of positive
    degree is 0 (4.1.10, p. 364). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerConvex
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentSliceFlatLength
  CurrentVariationSubadditive ScalarRectangleBoxDensity NormalCurrentsUP
  CurrentNormalMass CurrentAboveDimension CurrentWeakSequenceLimit
  CurrentWeakLimitOperations CurrentMassWeakLowerLimit ExtendedLowerLimit
  ExtendedLowerLimitUpperBound ExtendedRealBounds NonnegativeSum
  NonnegativeSumNatPrefix NonnegativeSumContinuity
  RectifiableCurrentApproximationUP RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentAlgebra
  IntegralCurrentNegate
  IntegralFlatSizeUP IntegralFlatSizeSealed IntegralFlatSizeComparison
  IntegralFlatSizeTriangle RealPower RealPowerExponentOrder
  RealPowerSuccessor ExtendedPositivePower
  BoundaryRectifiabilityIsoperimetric IndecomposableCurrentStatement
  IndecomposableCurrentNormalMass IndecomposableCurrentArithmetic
  IndecomposableCurrentObservation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentConsequence.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation Weak p u T :=
  (@is_current_weak_sequence_limit R h2 n p Full hFull u T).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation g d := (@isoperimetric_4_2_10_constant R n d).
Local Notation cst d := (@indecomposable_observation_constant R n d).

(** Source for [indecomposable_integral_flat_of]: I_(m,K)(R^n) is
    contained in script-F_(m,K)(R^n), 4.1.24, p. 381 (take S = 0). *)
Lemma indecomposable_integral_flat_of p (K : Index) (A : C p) :
  Integral p K A -> IFlat p K A.
Proof.
move=> hA; exists A, 0; split.
- exact: integral_current_is_rectifiable_supported.
- split; first exact: rectifiable_current_zero.
  by rewrite (lin0 (hom_linear (@current_boundary R h2 n p Full hFull)))
    addr0.
Qed.

(** Source for [indecomposable_size_congr]: script-F_K(T) depends on T
    only, 4.1.24, p. 382. *)
Lemma indecomposable_size_congr p (K : Index) (A B : C p)
    (hA : IFlat p K A) (hB : IFlat p K B) :
  A = B -> Size p K A hA = Size p K B hB.
Proof.
move=> e; subst B.
exact: integral_flat_size_unique (IntegralFlatSize.laws R h2 n p Full hFull
  K A hA) (IntegralFlatSize.laws R h2 n p Full hFull K A hB).
Qed.

(** Source for [indecomposable_size_le_mass]: script-F_K(A) <= M(A)
    for A in R_(m,K)(R^n), 4.1.24, p. 382 (take S = 0). *)
Lemma indecomposable_size_le_mass p (K : Index) (A : C p)
    (hA : IFlat p K A) : Rect p K A -> ((Size p K A hA)%:E <= M p A)%E.
Proof.
move=> hR.
have e : A = A + bd p (0 : C p.+1).
  by rewrite (lin0 (hom_linear (@current_boundary R h2 n p Full hFull)))
    addr0.
have h := integral_flat_size_lower (IntegralFlatSize.laws R h2 n p Full
  hFull K A hA) hR (@rectifiable_current_zero R h2 n p.+1 Full hFull K) e.
by rewrite (@current_mass_zero R h2 n p.+1 Full hFull) adde0 in h.
Qed.

(** Source for [indecomposable_partial_integral]: the partial sums
    S_k = sum_(i<k) R_i of members of I_(m,K)(R^n) belong to
    I_(m,K)(R^n), 4.1.24, p. 381. *)
Lemma indecomposable_partial_integral p (K : Index) (u : nat -> C p) :
  (forall i, Integral p K (u i)) ->
  forall k, Integral p K (\sum_(i < k) u i).
Proof.
move=> hu; elim=> [|k ih].
  by rewrite big_ord0; exact: integral_current_zero_supported.
rewrite big_ord_recr /=; exact: integral_current_add_supported ih (hu k).
Qed.

(** Source for [indecomposable_size_partial]: script-F_K(S_k) <=
    sum_(i<k) script-F_K(R_i), from the subadditivity of script-F_K,
    4.1.24, p. 382. *)
Lemma indecomposable_size_partial p (K : Index) (u : nat -> C p)
    (huK : forall i, Integral p K (u i)) (hu : forall i, IFlat p K (u i)) k
    (hS : IFlat p K (\sum_(i < k) u i)) :
  Size p K (\sum_(i < k) u i) hS <= \sum_(i < k) Size p K (u i) (hu i).
Proof.
elim: k hS=> [|k ih] hS.
  have h0 := @integral_flat_current_zero_supported R h2 n Full hFull K p.
  rewrite (indecomposable_size_congr hS h0 (big_ord0 _ _ _ _)) big_ord0.
  by rewrite (integral_flat_size_zero_current (IntegralFlatSize.laws R h2 n
    p Full hFull K 0 h0)).
have hk := indecomposable_integral_flat_of
  (indecomposable_partial_integral huK k).
have hsum := integral_flat_current_add_supported hk (hu k).
have e : \sum_(i < k.+1) u i = \sum_(i < k) u i + u k by rewrite big_ord_recr.
rewrite (indecomposable_size_congr hS hsum e) big_ord_recr /=.
apply: le_trans (integral_flat_size_subadditive hk (hu k) hsum) _.
by apply: lerD=> //; exact: ih.
Qed.
(** Source for [indecomposable_prefix_sum]: the sum of 2.1.1(3), p. 52,
    over {i : i < k} of finite nonnegative terms is the finite sum;
    supporting the series N(T) = sum N(R_i) of 4.2.25, p. 421. *)
Lemma indecomposable_prefix_sum (f : nat -> R) :
  (forall i, 0 <= f i) -> forall k,
  nonnegative_sum [set i | (i < k)%N] (fun i => (f i)%:E) =
    (\sum_(i < k) f i)%:E.
Proof.
move=> hf; elim=> [|k ih]; first by rewrite nonnegative_sum_nat_prefix_zero
  big_ord0.
rewrite nonnegative_sum_nat_prefix_succ; last by move=> i; rewrite lee_fin.
by rewrite ih big_ord_recr EFinD.
Qed.

(** Source for [indecomposable_series_bounds]: if sum_i f(i) = t
    (2.1.1(3), p. 52) with f >= 0, then the partial sums are at most t
    and approach t; supporting 4.2.25, p. 421. *)
Lemma indecomposable_series_bounds (f : nat -> R) (t : R) :
  (forall i, 0 <= f i) ->
  nonnegative_sum setT (fun i => (f i)%:E) = t%:E ->
  (forall k, \sum_(i < k) f i <= t) /\
  (forall d, 0 < d -> exists k, t - d < \sum_(i < k) f i).
Proof.
move=> hf ht; split.
  move=> k; rewrite -lee_fin -ht -(indecomposable_prefix_sum hf k).
  exact: nonnegative_sum_subset.
move=> d hd.
case: (pselect (exists k, t - d < \sum_(i < k) f i))=> // hno; exfalso.
have hmono : forall a b, (a <= b)%N ->
    [set i | (i < a)%N] `<=` [set i | (i < b)%N].
  by move=> a b hab i /= hi; exact: leq_trans hi hab.
have hcover : forall i, setT i -> exists k, [set i | (i < k)%N] i.
  by move=> i _; exists i.+1=> /=.
have hsup := @nonnegative_sum_increasing_supremum R nat setT
  (fun k => [set i | (i < k)%N]) (fun i => (f i)%:E) hmono
  (fun _ _ _ => I) hcover.
have hle : (nonnegative_sum setT (fun i => (f i)%:E) <= (t - d)%:E)%E.
  rewrite hsup; apply: extended_real_sup_least=> y [k ->].
  rewrite indecomposable_prefix_sum // lee_fin leNgt; apply/negP=> h.
  by apply: hno; exists k.
by move: hle; rewrite ht lee_fin; lra.
Qed.

(** Source for [indecomposable_tail_mass]: M(S_(k+d) - S_k) <=
    sum_(k<=i<k+d) N(R_i), by the subadditivity of M, 4.1.7, p. 358;
    supporting 4.2.25, p. 421. *)
Lemma indecomposable_tail_mass p (u : nat -> C p) :
  (forall i, integral p (u i)) -> forall k d,
  (M p (\sum_(i < k + d) u i - \sum_(i < k) u i) <=
    (\sum_(i < k + d) nm p (u i) - \sum_(i < k) nm p (u i))%:E)%E.
Proof.
move=> hu k; elim=> [|d ih].
  by rewrite addn0 !subrr (@current_mass_zero R h2 n p Full hFull).
rewrite addnS !big_ord_recr /= addrAC.
apply: le_trans (current_mass_subadditive _ _) _.
have hm : (M p (u (k + d)%N) <= (nm p (u (k + d)%N))%:E)%E.
  rewrite -(indecomposable_normal_mass_real (hu _)).
  exact: current_mass_le_normal_mass.
have -> : \sum_(i < k + d) nm p (u i) + nm p (u (k + d)%N) -
    \sum_(i < k) nm p (u i) =
  \sum_(i < k + d) nm p (u i) - \sum_(i < k) nm p (u i) +
    nm p (u (k + d)%N) by rewrite addrAC.
by rewrite EFinD; exact: leeD ih hm.
Qed.

(** Source for [indecomposable_remainder_mass]: if T = sum_i R_i
    (4.1.12, p. 368) and sum_(i<k) N(R_i) <= t for all k, then
    M(T - S_k) <= t - sum_(i<k) N(R_i), by the lower semicontinuity of
    M under weak convergence, 4.1.7, p. 358; supporting 4.2.25,
    p. 421. *)
Lemma indecomposable_remainder_mass p (u : nat -> C p) (T : C p) (t : R) :
  (forall i, integral p (u i)) ->
  Weak p (fun k => \sum_(i < k) u i) T ->
  (forall k, \sum_(i < k) nm p (u i) <= t) -> forall k,
  (M p (T - \sum_(i < k) u i) <= (t - \sum_(i < k) nm p (u i))%:E)%E.
Proof.
move=> hu hW hup k.
have hW' := @current_weak_limit_subtract_right R h2 n p Full hFull _ T
  (\sum_(i < k) u i) hW.
have hlow := current_mass_weak_lower_limit hW'.
apply: le_trans hlow _.
apply: (extended_lower_limit_eventual_upper_bound
  (extended_lower_limit_laws _)).
exists k=> l hl /=.
rewrite -(subnKC hl).
apply: le_trans (indecomposable_tail_mass hu k (l - k)) _.
by rewrite lee_fin lerD2r; exact: hup.
Qed.

(** Source for [indecomposable_power_eps]: x^((m+1)/m) = x x^(1/m)
    <= x eps^(1/m) for 0 <= x <= eps, m = j + 1; supporting 4.2.25,
    p. 421. *)
Lemma indecomposable_power_eps j (x e : R) :
  0 <= x -> x <= e ->
  real_power x (j.+2%:R / j.+1%:R) <= x * real_power e (j.+1%:R)^-1.
Proof.
move=> hx hxe.
have e1 : j.+2%:R / j.+1%:R = 1 + (j.+1%:R)^-1 :> R.
  by rewrite -natr1 mulrDl divff ?mul1r // pnatr_eq0.
have hp : 0 < (j.+1%:R)^-1 :> R by rewrite invr_gt0 ltr0n.
have [->|hx0] := eqVneq x 0.
  rewrite real_power_zero_base ?mul0r // e1 gt_eqF //.
  by apply: addr_gt0.
have hxp : 0 < x by rewrite lt_def hx0 hx.
rewrite e1 real_power_add_exponents_positive // real_power_one_exponent //.
apply: ler_wpM2l=> //; exact: real_power_monotone hx hxe hp.
Qed.

(** Source for [federer_4_2_25_consequence]: Federer 4.2.25, p. 421:
    "If T in I_(m,K)(R^n), K is convex and script-F_K(T) >
    c N(T) eps^(1/m), then there exists no sequence of currents
    R_i in I_(m,K)(R^n) such that T = sum R_i, N(T) = sum N(R_i),
    N(R_i) <= eps for all i", for m = j + 1 and every eps >= 0. *)
Theorem federer_4_2_25_consequence j :
  indecomposable_consequence_statement h2 n j.
Proof.
move=> K hConvex T hT eps hTK heps hlt [u [huK hW hNs hue]].
have hT' := indecomposable_integral_supported hTK.
have hu' i := indecomposable_integral_supported (huK i).
have eNu : (fun i => N j.+1 (u i)) = (fun i => (nm j.+1 (u i))%:E).
  by apply: funext=> i; exact: indecomposable_normal_mass_real (hu' i).
rewrite eNu (indecomposable_normal_mass_real hT') in hNs.
rewrite (indecomposable_normal_mass_real hT') -!EFinM lte_fin in hlt.
set t := nm j.+1 T in hNs hlt.
set x := real_power eps (j.+1%:R)^-1 in hlt.
have hue' i : nm j.+1 (u i) <= eps.
  by rewrite -lee_fin -(indecomposable_normal_mass_real (hu' i)).
have hf0 i : 0 <= nm j.+1 (u i) := indecomposable_normal_mass_ge0 _.
have [hup happ] := indecomposable_series_bounds hf0 (esym hNs).
have ht0 : 0 <= t := indecomposable_normal_mass_ge0 _.
have hx0 : 0 <= x := real_power_nonnegative _ _.
have hTR := integral_current_is_rectifiable_supported hTK.
have hSizeT : Size j.+1 K T hT <= t.
  rewrite -lee_fin; apply: le_trans (indecomposable_size_le_mass hT hTR) _.
  rewrite /t -(indecomposable_normal_mass_real hT').
  exact: current_mass_le_normal_mass.
have hc0 : 0 <= cst j.+1.
  rewrite /indecomposable_observation_constant; apply: mulr_ge0=> //.
  exact: exprn_ge0 (@indecomposable_constant_ge0 R n j.+1).
case: (posnP n)=> [hn|hn].
  have hc : cst j.+1 = 0.
    rewrite /indecomposable_observation_constant.
    by rewrite (@indecomposable_constant_zero R n j.+1 hn) !exprS !mul0r
      mulr0.
  have hj : (n < j.+1)%N by rewrite hn.
  have hT0 : T = 0 := @current_above_dimension R h2 n j.+1 hj Full hFull T.
  have ht : t = 0 by rewrite /t hT0 indecomposable_normal_mass_zero_real.
  rewrite hc !mul0r in hlt.
  lra.
have hc1 : 1 <= cst j.+1.
  rewrite /indecomposable_observation_constant.
  have hg := @indecomposable_constant_ge1 R n j.+1 hn.
  have hg4 : 1 <= g j.+1 ^+ 4 by apply: exprn_ege1.
  lra.
rewrite mulrAC in hlt.
case: (ltP eps 1)=> [he1|he1]; last first.
  have hx1 : 1 <= x.
    have hp : 0 <= (j.+1%:R)^-1 :> R by rewrite invr_ge0.
    have h := real_power_exponent_order_above_one he1 hp.
    by rewrite real_power_zero_exponent in h.
  have : t <= cst j.+1 * x * t by exact: ler_peMl ht0 (mulr_ege1 hc1 hx1).
  lra.
have hiF i := indecomposable_integral_flat_of (huK i).
have hSi i : Size j.+1 K (u i) (hiF i) <= cst j.+1 * x * nm j.+1 (u i).
  have hN1 : (N j.+1 (u i) < 1%:E)%E.
    rewrite (indecomposable_normal_mass_real (hu' i)) lte_fin.
    exact: le_lt_trans (hue' i) he1.
  have h := @federer_4_2_25_observation R h2 n j K hConvex (u i) (huK i) hN1
    (hiF i).
  rewrite (indecomposable_normal_mass_real (hu' i)) indecomposable_power_real
    -EFinM lee_fin in h.
  apply: le_trans h _.
  rewrite -mulrA; apply: ler_wpM2l=> //.
  rewrite [x * _]mulrC.
  exact: indecomposable_power_eps (hf0 i) (hue' i).
have hall : forall d, 0 < d -> Size j.+1 K T hT <= cst j.+1 * x * t + d.
  move=> d hd.
  have [k hk] := happ d hd.
  have hSkK := indecomposable_partial_integral huK k.
  have hRK : Integral j.+1 K (T - \sum_(i < k) u i).
    exact: integral_current_add_supported hTK
      (integral_current_negate_supported hSkK).
  have hSkF := indecomposable_integral_flat_of hSkK.
  have hRF := indecomposable_integral_flat_of hRK.
  have hTF := integral_flat_current_add_supported hSkF hRF.
  have e : T = \sum_(i < k) u i + (T - \sum_(i < k) u i).
    by rewrite addrC subrK.
  rewrite (indecomposable_size_congr hT hTF e).
  apply: le_trans (integral_flat_size_subadditive hSkF hRF hTF) _.
  have h1 := indecomposable_size_partial huK hiF hSkF.
  have h2' : \sum_(i < k) Size j.+1 K (u i) (hiF i) <=
      cst j.+1 * x * \sum_(i < k) nm j.+1 (u i).
    by rewrite mulr_sumr; apply: ler_sum=> i _; exact: hSi i.
  have h3 : cst j.+1 * x * \sum_(i < k) nm j.+1 (u i) <= cst j.+1 * x * t.
    by apply: ler_wpM2l; [exact: mulr_ge0|exact: hup].
  have h4 : Size j.+1 K (T - \sum_(i < k) u i) hRF <=
      t - \sum_(i < k) nm j.+1 (u i).
    rewrite -lee_fin; apply: le_trans (indecomposable_size_le_mass hRF
      (integral_current_is_rectifiable_supported hRK)) _.
    exact: indecomposable_remainder_mass hu' hW hup k.
  lra.
have hd : 0 < (Size j.+1 K T hT - cst j.+1 * x * t) / 2.
  by apply: divr_gt0=> //; lra.
have := hall _ hd.
lra.
Qed.
End IndecomposableCurrentConsequence.
