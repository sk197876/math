(** Federer (1969), 4.2.25, p. 421: polyhedral approximation of
    T in I_1(R^n) by sums of arcs.  Supporting file.

    The extension of (d) from P_1(R^n) to I_1(R^n) uses 4.2.19.  Here
    its corollary 4.2.21, p. 418, which is derived from 4.2.19, gives
    for T in I_1(R^n), a convex compact K with spt T c Int K and
    rho_i = 1/(i+1) currents P_i in P_1(R^n) with
      P_i - T in script-F_(1,K)(R^n),   script-F_K(P_i - T) <= rho_i,
      N(P_i) <= N(T) + rho_i,
    hence |(P_i - T)(phi)| <= rho_i F_K(phi) for every test form phi
    (4.1.12, p. 367, and 4.1.24, p. 382) and spt P_i c K.  By
    IndecomposableCurveBoundaryTest.v each P_i is a sum of arcs
    (f_c, L_c) with M(P_i) = sum_c L_c and sum_c N(f_c#[0, L_c]) <=
    N(P_i).  The nearest point map Q of K (4.1.16, p. 373), which fixes
    spt P_i, replaces f_c by Q o f_c: then every arc takes its values
    in K, Q_# f_c#[0, L_c] = (Q o f_c)#[0, L_c] (4.1.14, p. 371), and
    the three relations persist.  The arcs with values in K carry
    currents in I_(1,K)(R^n). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  LipschitzUP LipschitzBasic EuclideanConvexNearestMapUP
  EuclideanConvexNearestMapLaws EuclideanCompactNearestMap
  CurrentSpaces CurrentBoundary CurrentPointEvaluation
  CurrentSupportGeometry CurrentMassSealed
  CurrentMassBasic NormalCurrentsUP FlatCurrentsUP FlatCurrentFinite
  CurrentFlatNorm CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic CurrentFlatLipschitzPushforwardSealed
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatSizeComparison FlatCompactnessRetraction
  IntegralApproximationStatement IntegralApproximationCorollary
  IndecomposableCurrentStatement IndecomposableCurrentNormalMass
  IndecomposableCurrentRetraction
  IndecomposableCurveSegment IndecomposableCurvePath
  IndecomposableCurveMerge IndecomposableCurveBoundaryTest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveApproximation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation DT := (@current_test_space R h2 n Full hFull 1%N).
Local Notation action := (@current_value R h2 n Full hFull 1%N).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation Flat K := (@current_flat_test_seminorm R h2 n 1%N Full
  hFull K).
Local Notation FK K T := (@current_flat_norm R h2 n 1%N Full hFull K T).
Local Notation path := (@indecomposable_path R h2 n).
Local Notation plip := (@indecomposable_path_lipschitz R n).
Local Notation arc := ((R -> X) * R)%type.
Local Notation is_arc := (@indecomposable_arc R n).
Local Notation arcs := (@indecomposable_arcs R n).

(** Source for [indecomposable_flat_test_bound]: |A(phi)| <= r F_K(phi)
    if F_K(A) <= r, Federer 4.1.12, p. 367 (F_K(A) is the supremum of
    A(phi) over F_K(phi) <= 1). *)
Lemma indecomposable_flat_test_bound (K : Index) (A : C 1%N) (r : R)
    (phi : DT) :
  (FK K A <= r%:E)%E -> `|action A phi| <= r * Flat K phi.
Proof.
move=> hA.
have hFin : (FK K A < +oo)%E by exact: le_lt_trans hA (ltry _).
have [c [hc hValue]] := @current_flat_dual_finite_value R h2 n 1%N Full
  hFull K (action A) hFin.
have hAct := @current_flat_dual_finite_bound R h2 n 1%N Full hFull K
  (action A) c hValue phi.
apply: le_trans hAct _; apply: ler_wpM2r.
  exact: real_seminorm_nonnegative
    (@current_flat_test_is_seminorm R h2 n 1%N Full hFull K) phi.
by move: hA; rewrite /current_flat_norm hValue lee_fin.
Qed.

(** Source for [indecomposable_size_test_bound]: |A(phi)| <=
    script-F_K(A) F_K(phi) for A in script-F_(1,K)(R^n), Federer
    4.1.24, p. 382 (F_K <= script-F_K), and 4.1.12, p. 367. *)
Lemma indecomposable_size_test_bound (K : Index) (A : C 1%N)
    (hA : IFlat 1%N K A) (phi : DT) :
  `|action A phi| <= Size 1%N K A hA * Flat K phi.
Proof.
apply: indecomposable_flat_test_bound.
exact: (@ordinary_flat_le_integral_flat_size R h2 n 1%N Full hFull K A
  _ hA (IntegralFlatSize.laws R h2 n 1%N Full hFull K A hA)).
Qed.

(** Source for [indecomposable_arc_in]: an arc (f, L) whose values
    lie in the set A, Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arc_in (A : set X) (c : arc) : Prop :=
  is_arc c /\ forall t, A (c.1 t).

(** Source for [indecomposable_arcs_in]: every member of s is an arc
    with values in A, Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arcs_in (A : set X) (s : seq arc) : Prop :=
  foldr (fun c P => indecomposable_arc_in A c /\ P) True s.

(** Source for [indecomposable_arc_family_in]: P = sum_c f_c#[0, L_c],
    M(P) = sum_c L_c and sum_c N(f_c#[0, L_c]) <= N(P) for a sequence
    of arcs with values in A, the representations of the currents of
    P_1(R^n) in Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arc_family_in (A : set X) (P : C 1%N)
    (s : seq arc) : Prop :=
  [/\ indecomposable_arcs_in A s, P = \sum_(c <- s) path c.1 0 c.2,
    M 1%N P = (\sum_(c <- s) c.2)%:E &
    (\sum_(c <- s) N 1%N (path c.1 0 c.2) <= N 1%N P)%E].

(** Source for [indecomposable_arcs_in_arcs]: arcs with values in A
    are arcs, Federer 4.2.25, p. 421. *)
Lemma indecomposable_arcs_in_arcs (A : set X) (s : seq arc) :
  indecomposable_arcs_in A s -> arcs s.
Proof. by elim: s=> //= c s ih [[hc _] hs]; split=> //; exact: ih. Qed.

Section ConvexRetraction.
Variable K : Index.
Hypothesis hConvex : is_inner_convex (smooth_compact_carrier K).
Hypothesis hNe : smooth_compact_carrier K !=set0.
Local Notation A := (smooth_compact_carrier K).
Local Notation Q := (@euclidean_compact_convex_nearest_map R n A
  (smooth_compact_is_compact K) hNe hConvex).
Local Notation hQ := (@euclidean_compact_convex_nearest_map_laws R n A
  (smooth_compact_is_compact K) hNe hConvex).
Local Notation push p T :=
  (@indecomposable_convex_push R h2 n K hConvex hNe p T).

(** Source for [indecomposable_retract_norm]: |Q(x) - Q(y)| <= |x - y|
    for the nearest point map Q of K, Federer 4.1.16, p. 373. *)
Lemma indecomposable_retract_norm (x y : X) : NX (Q x - Q y) <= NX (x - y).
Proof.
have [_ h] := @indecomposable_convex_map_bound R n K hConvex hNe.
by have := h x y Logic.I Logic.I; rewrite !real_norm_metric_distanceE
  mul1r.
Qed.

(** Source for [indecomposable_arc_retract]: (Q o f, L) is an arc with
    values in K for every arc (f, L), Federer 4.2.25, p. 421, with
    Lip(Q) <= 1 (4.1.16, p. 373). *)
Lemma indecomposable_arc_retract (c : arc) :
  is_arc c -> indecomposable_arc_in A (fun t => Q (c.1 t), c.2).
Proof.
move=> [h0 [_ hL] ha hb]; split=> /=; last first.
  by move=> t; exact: (@euclidean_convex_nearest_map_range R n A Q hQ).
split=> //=.
- split; first exact: ler01.
  move=> s t; apply: le_trans (indecomposable_retract_norm _ _) _.
  exact: hL.
- by move=> t ht; rewrite (ha t ht).
- by move=> t ht; rewrite (hb t ht).
Qed.

(** Source for [indecomposable_path_retract]: Q_# f#[0, L] =
    (Q o f)#[0, L] for an arc (f, L), Federer 4.1.14, p. 371. *)
Lemma indecomposable_path_retract (c : arc) :
  is_arc c -> push 1%N (path c.1 0 c.2) = path (fun t => Q (c.1 t)) 0 c.2.
Proof.
move=> [_ hL _ _].
have hI := @indecomposable_path_integral R h2 n c.1 1 0 c.2 hL.
have hF := indecomposable_integral_flat hI.
rewrite /indecomposable_convex_push (flat_compactness_push_value _ hF).
exact: (@indecomposable_path_compose R h2 n c.1 Q 1 0 c.2 hL
  (@indecomposable_convex_map_local R n K hConvex hNe)).
Qed.

(** Source for [indecomposable_path_in_integral]: f#[0, L] belongs to
    I_(1,K)(R^n) for an arc (f, L) with values in K, Federer 4.1.14,
    p. 371, and 4.1.24, p. 381 (Q_# f#[0, L] = (Q o f)#[0, L] =
    f#[0, L]). *)
Lemma indecomposable_path_in_integral (c : arc) :
  indecomposable_arc_in A c -> Integral 1%N K (path c.1 0 c.2).
Proof.
move=> [hc hK].
have [_ hL _ _] := hc.
have hI := @indecomposable_path_integral R h2 n c.1 1 0 c.2 hL.
have := @indecomposable_convex_push_integral R h2 n K hConvex hNe 1%N _ hI.
rewrite (indecomposable_path_retract hc).
have -> : (fun t => Q (c.1 t)) = c.1.
  apply: funext=> t.
  exact: (@euclidean_convex_nearest_map_fixed R n A Q hQ) (hK t).
by [].
Qed.

(** Source for [indecomposable_retracted_family]: a current P in
    P_1(R^n) with spt P c K is a sum of arcs with values in K,
    P = sum_c f_c#[0, L_c], M(P) = sum_c L_c and sum_c N(f_c#[0, L_c])
    <= N(P), Federer 4.2.25, p. 421 (IndecomposableCurveBoundaryTest.v),
    with the nearest point map of K (4.1.16, p. 373; 4.1.14,
    p. 371). *)
Lemma indecomposable_retracted_family (P : C 1%N) :
  @is_integral_polyhedral_current R h2 n 1%N Full hFull P ->
  spt 1%N P `<=` A ->
  exists s : seq arc, indecomposable_arc_family_in A P s.
Proof.
move=> hP hPK.
have [s [[hA hS hM] _ hN]] :=
  @indecomposable_polyhedral_separated_family R h2 n P hP.
pose r (c : arc) : arc := (fun t => Q (c.1 t), c.2).
exists [seq r c | c <- s].
have hInt : integral 1%N P :=
  integral_polyhedral_current_is_integral hP.
have hFix : push 1%N P = P.
  rewrite /indecomposable_convex_push.
  apply: flat_compactness_push_fixed.
    exact: indecomposable_integral_flat.
  by move=> x hx; exact: (@euclidean_convex_nearest_map_fixed R n A Q hQ)
    (hPK x hx).
have hSum (t : seq arc) : arcs t ->
    push 1%N (\sum_(c <- t) path c.1 0 c.2) =
    \sum_(c <- [seq r c | c <- t]) path c.1 0 c.2.
  elim: t=> [|c t ih] /= ht.
    rewrite !big_nil /indecomposable_convex_push.
    apply: flat_compactness_push_fixed.
      exact: (@indecomposable_integral_flat R h2 n 1%N 0
        (@indecomposable_integral_zero R h2 n 1%N)).
    by move=> x hx; exact: (@euclidean_convex_nearest_map_fixed R n A Q hQ)
      (@current_support_zero_subset R h2 n 1%N Full hFull K x hx).
  case: ht=> hc ht.
  have [_ hL _ _] := hc.
  have hIc := @indecomposable_path_integral R h2 n c.1 1 0 c.2 hL.
  have hIt : integral 1%N (\sum_(c <- t) path c.1 0 c.2).
    elim: t ht {ih}=> [|d t ih] ht.
      by rewrite big_nil; exact: indecomposable_integral_zero.
    case: ht=> hd ht; have [_ hdL _ _] := hd.
    rewrite big_cons; apply: indecomposable_integral_add.
      exact: (@indecomposable_path_integral R h2 n d.1 1 0 d.2 hdL).
    exact: ih.
  rewrite !big_cons /indecomposable_convex_push.
  rewrite (flat_compactness_push_add _ (indecomposable_integral_flat hIc)
    (indecomposable_integral_flat hIt)).
  rewrite -/(push 1%N (path c.1 0 c.2)) (indecomposable_path_retract hc).
  by rewrite -/(push 1%N _) (ih ht).
split.
- elim: s hA {hS hM hN}=> //= c s ih [hc hs].
  split; first exact: indecomposable_arc_retract.
  exact: ih.
- by rewrite -(hSum s hA) -hS hFix.
- by rewrite hM big_map.
- apply: le_trans hN; rewrite big_map.
  elim: s hA {hS hM hSum}=> [|c s ih] /=; first by rewrite !big_nil.
  move=> [hc hs]; rewrite !big_cons.
  apply: leeD; last exact: ih.
  rewrite -(indecomposable_path_retract hc).
  have [_ hL _ _] := hc.
  exact: (@indecomposable_convex_push_normal_mass R h2 n K hConvex hNe 1%N
    _ (@indecomposable_path_integral R h2 n c.1 1 0 c.2 hL)).
Qed.
End ConvexRetraction.

(** Source for [indecomposable_approximation_sequence]: for T in
    I_1(R^n) and a convex compact K with spt T c Int K there are
    P_i in P_1(R^n) and sums of arcs with values in K such that, with
    rho_i = 1/(i+1),
      |(P_i - T)(phi)| <= rho_i F_K(phi),   N(P_i) <= N(T) + rho_i,
      P_i = sum_c f_c#[0, L_c],  M(P_i) = sum_c L_c,
      sum_c N(f_c#[0, L_c]) <= N(P_i),
    Federer 4.2.25, p. 421 ("by use of 4.2.19"), through 4.2.21,
    p. 418. *)
Lemma indecomposable_approximation_sequence (K : Index) (T : C 1%N) :
  is_inner_convex (smooth_compact_carrier K) ->
  smooth_compact_carrier K !=set0 -> integral 1%N T ->
  (forall x, spt 1%N T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  exists (P : nat -> C 1%N) (s : nat -> seq arc), forall i,
    [/\ forall phi : DT, `|action (P i - T) phi| <=
          (i.+1%:R)^-1 * Flat K phi,
      (N 1%N (P i) <= N 1%N T + ((i.+1%:R)^-1)%:E)%E &
      indecomposable_arc_family_in (smooth_compact_carrier K) (P i) (s i)].
Proof.
move=> hK hNe hT hInt.
have hTK : spt 1%N T `<=` smooth_compact_carrier K.
  move=> x hx; have [r [hr hb]] := hInt x hx.
  by have := hb 0; rewrite addr0; apply; rewrite inner_norm0.
have hOne i : exists Ps : C 1%N * seq arc,
    [/\ forall phi : DT, `|action (Ps.1 - T) phi| <=
          (i.+1%:R)^-1 * Flat K phi,
      (N 1%N Ps.1 <= N 1%N T + ((i.+1%:R)^-1)%:E)%E &
      indecomposable_arc_family_in (smooth_compact_carrier K) Ps.1 Ps.2].
  have hrho : 0 < (i.+1%:R : R)^-1 by rewrite invr_gt0 ltr0n.
  have [P [hP hPT hSz hN]] :=
    @federer_4_2_21 R h2 n 1%N K T (i.+1%:R)^-1 hT hrho hInt.
  have hPTK : spt 1%N (P - T) `<=` smooth_compact_carrier K.
    exact: (@flat_current_supported_support R h2 n 1%N Full hFull K _
      (@integral_flat_current_is_flat_supported R h2 n Full hFull K 1%N _
        hPT)).
  have hPK : spt 1%N P `<=` smooth_compact_carrier K.
    have e : P = (P - T) + T by rewrite subrK.
    rewrite e; exact: integral_approximation_support_add.
  have [s hs] := indecomposable_retracted_family hK hNe hP hPK.
  exists (P, s); split=> //= phi.
  apply: le_trans (indecomposable_size_test_bound hPT phi) _.
  apply: ler_wpM2r; last exact: hSz.
  exact: real_seminorm_nonnegative
    (@current_flat_test_is_seminorm R h2 n 1%N Full hFull K) phi.
have [Ps hPs] := choice hOne.
by exists (fun i => (Ps i).1), (fun i => (Ps i).2).
Qed.
End IndecomposableCurveApproximation.
