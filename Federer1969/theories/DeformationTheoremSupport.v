(** Federer (1969), 4.2.9, pp. 406-407: the support conclusions (4) and
    (5) of the deformation theorem at eps = 1, for a translation a in
    A = [-1, 1]^n.  Federer's argument is the remark "spt P u spt S c
    {x : dist(x, spt T) <= 2 n eps}" together with the inclusions
    spt[(sigma_i o tau_a)#v T] c sigma_i[spt T ~ W''_(n-i-1)] c W'_i
    (4.2.6, p. 403) and spt H_v(f, g)T c h([0, 1] x spt T), h the affine
    homotopy from f to g (4.2.2, p. 397).  Here these inclusions are
    proved for the mass limits defining f_{#v}T and H_v(f, g)T: a mass
    limit of currents supported in a compact set K is supported in K
    (4.1.7, p. 358, and 4.1.12, p. 368).  The displacement bound is
    |g_i(x) - x| <= |sigma_i(x + a) - (x + a)| + |a| <= 2 n^(1/2) <= 2 n
    (4.2.6, p. 403), and the segment from sigma_(m-1)(y) to sigma_m(y)
    stays in W'_m because sigma_(m-1)(y) = sigma_(m-1)(sigma_m(y)) agrees
    with sigma_m(y) in every odd coordinate of sigma_m(y). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerNormInequalities
  InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HomeomorphismUP InnerOwnNormTopology EuclideanCubeRadius VectorSetSum
  CurrentSpaces CurrentBoundary CurrentBoundarySupport NormalCurrentsUP
  SmoothCompactSet CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentSlicesUP CurrentWeakSequenceLimit CurrentWeakLimitOperations
  CurrentMassWeakConvergence ArchimedeanReciprocal
  EuclideanClosedSupportTube CubicalSkeleton CubicalSkeletonParity
  CubicalSkeletonTopology CubicalRetraction CubicalRetractionComposition
  CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationLimit AdmissibleDeformationImage
  AdmissibleDeformationChainImage AdmissibleDeformationPushforward
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainValue
  AdmissibleDeformationEndpoints DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  DeformationTheoremMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheoremSupportLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p P := (@current_support R h2 n Full hFull p P).

(** Source for [deformation_limit_support]: supporting lemma for
    Federer 4.2.9(4), (5), p. 406, and the limits of 4.2.2, p. 397: if
    S = lim_(r->0+) G(r) in mass and spt G(r) c K for all r > 0, K
    compact, then spt S c K (mass convergence implies weak convergence,
    4.1.7, p. 358, and supports in a fixed compact set are weakly
    closed, 4.1.12, p. 368). *)
Lemma deformation_limit_support p (G : R -> C p) (S : C p) (K : set X) :
  compact [set x : XT | K x] ->
  @is_admissible_limit R h2 n p Full hFull G S ->
  (forall r, 0 < r -> spt p (G r) `<=` K) -> spt p S `<=` K.
Proof.
move=> hK hS hG.
pose J := @Build_smooth_compact_set R X NX hNX Full K (fun _ _ => I) hK.
pose w (j : nat) := G j.+1%:R^-1.
have hpos (j : nat) : 0 < j.+1%:R^-1 :> R by rewrite invr_gt0 ltr0n.
have hw : @is_current_weak_sequence_limit R h2 n p Full hFull w S.
  apply: current_mass_convergence_is_weak=> e he.
  have he2 : 0 < e / 2 by rewrite divr_gt0.
  have [d [hd hSd]] := hS _ he2.
  have [k hk] := real_reciprocal_below hd.
  exists k=> L hkL.
  have hLd : L.+1%:R^-1 < d.
    apply: le_lt_trans hk.
    by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
  apply: le_lt_trans (hSd _ (hpos L) hLd) _.
  by rewrite lte_fin ltr_pdivrMr // ltr_pMr // ltr1n.
exact: (current_weak_limit_support_compact (K := J) hw
  (fun j => hG _ (hpos j))).
Qed.

(** Source for [deformation_sum_support]: supporting lemma for
    Federer 4.2.9(4), p. 406: spt(sum_i F_i) c K whenever every
    spt F_i c K, for finitely many currents F_i (S and Q are such sums,
    p. 407). *)
Lemma deformation_sum_support p (r : seq nat) (F : nat -> C p)
    (K : set X) :
  (forall i, i \in r -> spt p (F i) `<=` K) ->
  spt p (\sum_(i <- r) F i) `<=` K.
Proof.
elim: r=> [|i r ih] hF.
  rewrite big_nil=> x hx.
  by have := current_support_zero_subset (smooth_compact_empty hNX Full) hx.
rewrite big_cons -[F i]scale1r=> x /current_support_linear_union [hx|hx].
  exact: hF i (mem_head i r) x hx.
apply: (ih _ x hx)=> l hl; apply: hF.
by rewrite in_cons hl orbT.
Qed.

(** Source for [deformation_support_sub]: supporting lemma for
    Federer 4.2.9(4), p. 406: spt(A - B) c K whenever spt A c K and
    spt B c K (P is such a difference, p. 407). *)
Lemma deformation_support_sub p (A B : C p) (K : set X) :
  spt p A `<=` K -> spt p B `<=` K -> spt p (A - B) `<=` K.
Proof.
move=> hA hB x; rewrite -scaleN1r addrC.
by move=> /current_support_linear_union [hx|hx]; [exact: hB|exact: hA].
Qed.

(** Source for [deformation_pushforward_support]: supporting lemma for
    Federer 4.2.9(4), (5), p. 406: spt f_{#w}T c K whenever K is
    compact and f(x) is in K for x in spt T with w(x) > 0, since
    f_{#w}T = lim f#(T restricted to U_r) and
    spt f#(T restricted to U_r) c f[spt T n {w > 0}] (4.2.2, p. 397). *)
Lemma deformation_pushforward_support (w : X -> R)
    (hw : is_admissible_weight w) (f : X -> X)
    (hf : @is_admissible_function R n n w f) p (T : C p)
    (hT : is_admissible_current w T) (K : set X) :
  compact [set x : XT | K x] ->
  (forall x, spt p T x -> 0 < w x -> K (f x)) ->
  spt p (admissible_pushforward hw hf hT) `<=` K.
Proof.
move=> hK hfK.
have [hLim _ _ _] := federer_4_2_2_pushforward hw hf hT.
apply: (deformation_limit_support hK hLim)=> r hr y.
move=> /(admissible_image_support
  (admissible_superlevel_image_flat hw (admissible_current_degree hT) hr)).
move=> [x [hxW hxT] <-].
exact: hfK (current_measurable_restriction_support_subset hxT) hxW.
Qed.

(** Source for [deformation_chain_support]: supporting lemma for
    Federer 4.2.9(4), (5), p. 406: spt H_w(f, g)T c K whenever K is
    compact and (1 - t) f(x) + t g(x) is in K for x in spt T with
    w(x) > 0 and 0 <= t <= 1, since H_w(f, g)T is the mass limit of the
    images h#([0, 1] x (T restricted to U_r)) (4.2.2, p. 397). *)
Lemma deformation_chain_support (w : X -> R) (hw : is_admissible_weight w)
    (f g : X -> X) (hf : @is_admissible_function R n n w f)
    (hg : @is_admissible_function R n n w g) p (T : C p)
    (hT : is_admissible_current w T) (K : set X) :
  compact [set x : XT | K x] ->
  (forall x t, spt p T x -> 0 < w x -> 0 <= t <= 1 ->
    K ((1 - t) *: f x + t *: g x)) ->
  spt (1 + p)%N (admissible_deformation_chain hw hf hg hT) `<=` K.
Proof.
move=> hK hfgK.
have [hLim _ _] := federer_4_2_2_deformation_chain hw hf hg hT.
apply: (deformation_limit_support hK hLim)=> r hr y.
move=> /(admissible_chain_image_support
  (admissible_superlevel_image_flat hw (admissible_current_degree hT) hr)).
move=> [t [x [ht hxW hxT <-]]].
exact: hfgK (current_measurable_restriction_support_subset hxT) hxW ht.
Qed.
End DeformationTheoremSupportLimit.

Section DeformationTheoremSupportGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space hB).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Local Notation g := (@deformation_map R n).
Local Notation tube := (@euclidean_closed_support_tube R n).
Implicit Types (x y z a : X) (i j k : nat).

(** Source for [deformation_map_displacement]: |g_i(x) - x| <=
    2 n^(1/2) for a in A = [-1, 1]^n and u_k(x + a) > 0, k <= i:
    |sigma_i(x + a) - (x + a)| <= n^(1/2) (4.2.6, p. 403) and
    |a| <= n^(1/2); supporting lemma for Federer 4.2.9(4), p. 406. *)
Lemma deformation_map_displacement k i a x : (k <= i)%N ->
  (i <= n.+1)%N -> 0 < u k (x + a) -> cubical_unit_cube a ->
  NX (g i a x - x) <= 2 * Num.sqrt n%:R.
Proof.
move=> hki hin hu ha.
have hs0 : 0 <= Num.sqrt n%:R :> R := sqrtr_ge0 _.
have [hi|hni] := leqP i n; last first.
  have -> : i = n.+1 by apply/eqP; rewrite eqn_leq hin hni.
  rewrite deformation_map_last subrr (inner_norm0 hB).
  by rewrite mulr_ge0 ?ler0n.
rewrite deformation_map_lower //.
have hui : 0 < u i (x + a).
  exact: lt_le_trans hu (cubical_retraction_weight_le (x + a) hki).
have h1 := federer_4_2_6_retraction_displacement hui.
have h2 : NX a <= Num.sqrt n%:R.
  rewrite -[X in _ <= X]mulr1.
  by apply: euclidean_coordinate_cube_norm_bound=> [|j];
    [exact: ler01|exact: ha].
have -> : sigma i (x + a) - x = (sigma i (x + a) - (x + a)) + a.
  by rewrite opprD addrA subrK.
apply: le_trans (inner_norm_triangle hB _ _) _.
by rewrite mulr_natl mulr2n; exact: lerD.
Qed.

(** Source for [deformation_segment_displacement]: every point
    (1 - t) g_i(x) + t g_(i+1)(x), 0 <= t <= 1, lies within 2 n^(1/2)
    of x, for a in A and u_k(x + a) > 0, k <= i <= n; supporting lemma
    for Federer 4.2.9(4), p. 406 (supports of the chains S_i, Q_i,
    p. 407). *)
Lemma deformation_segment_displacement k i a x (t : R) : (k <= i)%N ->
  (i <= n)%N -> 0 < u k (x + a) -> cubical_unit_cube a -> 0 <= t <= 1 ->
  NX ((1 - t) *: g i a x + t *: g i.+1 a x - x) <= 2 * Num.sqrt n%:R.
Proof.
move=> hki hin hu ha /andP [ht0 ht1].
have hA := deformation_map_displacement hki (leqW hin) hu ha.
have hB' := deformation_map_displacement (leqW hki) hin hu ha.
have -> : (1 - t) *: g i a x + t *: g i.+1 a x - x =
    (1 - t) *: (g i a x - x) + t *: (g i.+1 a x - x).
  rewrite !scalerBr addrACA -opprD -scalerDl subrK scale1r.
  by [].
apply: le_trans (inner_norm_triangle hB _ _) _.
rewrite !(inner_normZ hB) (ger0_norm ht0) ger0_norm ?subr_ge0 //.
have -> : 2 * Num.sqrt n%:R =
    (1 - t) * (2 * Num.sqrt n%:R) + t * (2 * Num.sqrt n%:R).
  by rewrite -mulrDl subrK mul1r.
by apply: lerD; apply: ler_wpM2l; rewrite ?subr_ge0.
Qed.

(** Source for [deformation_tube_member]: y is in
    {z : dist(z, A) <= 2 n} whenever x is in A and |y - x| <= 2 n^(1/2),
    since n^(1/2) <= n; supporting lemma for Federer 4.2.9(4),
    p. 406. *)
Lemma deformation_tube_member (A : set X) x y : (0 < n)%N -> A x ->
  NX (y - x) <= 2 * Num.sqrt n%:R -> tube A (2 * n%:R) y.
Proof.
move=> hn hx hy.
rewrite /euclidean_closed_support_tube.
have -> : y = x + (y - x) by rewrite addrC subrK.
apply: vector_set_sum_contains=> //=.
apply: le_trans hy _.
by rewrite ler_pM2l ?ltr0n //; exact (deformation_sqrt_le R hn).
Qed.

(** Source for [deformation_tube_compact]: the tube
    {x : dist(x, A) <= r} = A + {v : |v| <= r} about a compact set A is
    compact (4.1.18, pp. 375-376); supporting lemma for Federer
    4.2.9(4), p. 406. *)
Lemma deformation_tube_compact (A : set X) (r : R) :
  compact [set x : XT | A x] -> compact [set x : XT | tube A r x].
Proof.
move=> hA.
have hE : compact (A : set E).
  have hAE : (A : set E) = (fun x : XT => (x : E)) @` [set x : XT | A x].
    by apply/seteqP; split=> [x hx|_ [x hx <-]] //; exists x.
  rewrite hAE; apply: continuous_compact hA; apply: continuous_subspaceT.
  exact: homeomorphism_inverse_continuous (inner_own_norm_homeomorphism hB).
have hT : compact (tube A r : set E) :=
  euclidean_closed_support_tube_compact hE.
have -> : [set x : XT | tube A r x] =
    (fun x : E => (x : XT)) @` (tube A r : set E).
  by apply/seteqP; split=> [x hx|_ [x hx <-]] //; exists x.
apply: continuous_compact hT; apply: continuous_subspaceT.
exact: homeomorphism_continuous (inner_own_norm_homeomorphism hB).
Qed.

(** Source for [deformation_skeleton_tube_compact]: the intersection of
    the tube about a compact set with the closed skeleton W'_k (4.2.5,
    p. 402) is compact; supporting lemma for Federer 4.2.9(5),
    p. 406. *)
Lemma deformation_skeleton_tube_compact (A : set X) (r : R) k :
  compact [set x : XT | A x] ->
  compact [set x : XT | (tube A r `&` cubical_skeleton n k) x].
Proof.
move=> hA.
exact (compact_closedI (deformation_tube_compact hA)
  (@federer_4_2_5_skeleton_closed R n k)).
Qed.

(** Source for [deformation_map_skeleton]: g_i(x) = sigma_i(x + a) is
    in W'_i for i <= n and u_k(x + a) > 0, k <= i, since sigma_i maps
    R^n ~ W''_(n-i-1) into W'_i (4.2.6, p. 403); supporting lemma for
    Federer 4.2.9(5), p. 406. *)
Lemma deformation_map_skeleton k i a x : (k <= i)%N -> (i <= n)%N ->
  0 < u k (x + a) -> cubical_skeleton n i (g i a x).
Proof.
move=> hki hin hu; rewrite deformation_map_lower //.
apply: federer_4_2_6_retraction_skeleton hin _.
exact: lt_le_trans hu (cubical_retraction_weight_le (x + a) hki).
Qed.

(** Source for [deformation_odd_fixed]: sigma_j(z)_i = z_i whenever
    z_i is odd and u_j(z) > 0, since then |z_i - c_i| = 1 for the
    nearest even integer c_i and the clamp leaves the value
    (z_i - c_i)/u_j(z) at z_i - c_i (4.2.6, p. 403); supporting lemma
    for Federer 4.2.9(5), p. 406. *)
Lemma deformation_odd_fixed j z (i : 'I_n) : 0 < u j z ->
  cubical_odd (z i) -> sigma j z i = z i.
Proof.
move=> hpos hodd.
rewrite /cubical_retraction ffunE.
have hd : `|z i - cubical_even_round (z i)| = 1.
  by apply/eqP; rewrite -cubical_even_distance1 in hodd; exact: hodd.
have hb : 0 < u j z <= 1.
  by rewrite hpos; have /andP [] := federer_4_2_6_weight_bounds j z.
by rewrite (cubical_clamp_unit hd hb) addrC subrK.
Qed.

(** Source for [deformation_segment_skeleton_retraction]: for j < n and
    u_j(y) > 0 the segment from sigma_j(y) to sigma_(j+1)(y) lies in
    W'_(j+1): sigma_j(y) = sigma_j(sigma_(j+1)(y)) (4.2.6, p. 404)
    agrees with z = sigma_(j+1)(y) in W'_(j+1) in every odd coordinate
    of z; supporting lemma for Federer 4.2.9(5), p. 406
    (spt Q_(m-1) c W'_m, p. 407). *)
Lemma deformation_segment_skeleton_retraction j y (t : R) : (j < n)%N ->
  0 < u j y -> cubical_skeleton n j.+1 ((1 - t) *: sigma j y +
    t *: sigma j.+1 y).
Proof.
move=> hjn hu.
have [hpos <-] := federer_4_2_6_retraction_compose hjn hu.
have hu1 : 0 < u j.+1 y.
  exact: lt_le_trans hu (cubical_retraction_weight_le y (leqnSn j)).
have hz := federer_4_2_6_retraction_skeleton hjn hu1.
move: (sigma j.+1 y) hz hpos=> z hz hpos.
rewrite federer_4_2_5_skeleton /= in hz *.
apply: leq_trans hz _; apply: subset_leq_card; apply/fintype.subsetP=> i.
rewrite !inE=> hodd.
have -> : ((1 - t) *: sigma j z + t *: z) i =
    (1 - t) * sigma j z i + t * z i by rewrite !ffunE.
by rewrite (deformation_odd_fixed hpos hodd) -mulrDl subrK mul1r.
Qed.

(** Source for [deformation_segment_skeleton]: for j < n and
    u_j(x + a) > 0 every point (1 - t) g_j(x) + t g_(j+1)(x) lies in
    W'_(j+1); supporting lemma for Federer 4.2.9(5), p. 406. *)
Lemma deformation_segment_skeleton j a x (t : R) : (j < n)%N ->
  0 < u j (x + a) ->
  cubical_skeleton n j.+1 ((1 - t) *: g j a x + t *: g j.+1 a x).
Proof.
move=> hjn hu.
rewrite (deformation_map_lower a x (ltnW hjn)) (deformation_map_lower a x hjn).
exact: deformation_segment_skeleton_retraction.
Qed.
End DeformationTheoremSupportGeometry.

Section DeformationTheoremSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation spt p P := (@current_support R h2 n Full hFull p P).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation g := (@deformation_map R n).
Local Notation tube := (@euclidean_closed_support_tube R n).
Implicit Types (a x : X) (i j k p : nat).
Hypothesis hn : (0 < n)%N.

(** Source for [deformation_weight_positive]: v_k(x) > 0 implies
    u_k(x + a) > 0, v_k = (u_k o tau_a)/n; supporting lemma for
    Federer 4.2.9, p. 406. *)
Lemma deformation_weight_positive k a x : 0 < v k a x -> 0 < u k (x + a).
Proof.
by rewrite /deformation_weight pmulr_lgt0 // invr_gt0 ltr0n.
Qed.

(** Source for [deformation_push_support]: spt (g_i)#v_k T c K for
    compact K containing g_i(x) whenever x is in spt T and
    u_k(x + a) > 0 (k <= i <= n + 1); supporting lemma for Federer
    4.2.9(4), (5), p. 406. *)
Lemma deformation_push_support k i a p (T : C p) (K : set X) :
  (k <= n)%N -> (k <= i)%N -> (i <= n.+1)%N ->
  is_admissible_current (v k a) T -> compact [set x : XT | K x] ->
  (forall x, spt p T x -> 0 < u k (x + a) -> K (g i a x)) ->
  spt p (deformation_push k i a T) `<=` K.
Proof.
move=> hkn hki hin hT hK hgK.
rewrite (deformation_push_eq (deformation_map_admissible a hn hkn hki hin) hT).
apply: deformation_pushforward_support hK _=> x hx hvx.
exact: hgK hx (deformation_weight_positive hvx).
Qed.

(** Source for [deformation_step_support]: spt H_v_k(g_i, g_(i+1))T c K
    for compact K containing (1 - t) g_i(x) + t g_(i+1)(x) whenever x is
    in spt T, u_k(x + a) > 0 and 0 <= t <= 1 (k <= i <= n); supporting
    lemma for Federer 4.2.9(4), (5), p. 406. *)
Lemma deformation_step_support k i a p (T : C p) (K : set X) :
  (k <= n)%N -> (k <= i)%N -> (i <= n)%N ->
  is_admissible_current (v k a) T -> compact [set x : XT | K x] ->
  (forall x (t : R), spt p T x -> 0 < u k (x + a) -> 0 <= t <= 1 ->
    K ((1 - t) *: g i a x + t *: g i.+1 a x)) ->
  spt (1 + p)%N (deformation_step k i a T) `<=` K.
Proof.
move=> hkn hki hin hT hK hgK.
rewrite (deformation_step_eq (deformation_map_admissible a hn hkn hki
  (leqW hin)) (deformation_map_admissible a hn hkn (leqW hki) hin) hT).
apply: deformation_chain_support hK _=> x t hx hvx ht.
exact: hgK hx (deformation_weight_positive hvx) ht.
Qed.

(** Source for [deformation_chain_support_tube]: the chain
    sum_(i=k)^n H_v_k(g_i, g_(i+1))T is supported in
    {x : dist(x, spt T) <= 2 n} for a in A and compact spt T; this is
    the inclusion for S and Q in Federer 4.2.9(4), p. 406. *)
Lemma deformation_chain_support_tube k a p (T : C p) : (k <= n)%N ->
  cubical_unit_cube a -> is_admissible_current (v k a) T ->
  compact [set x : XT | spt p T x] ->
  spt (1 + p)%N (deformation_chain k a T) `<=` tube (spt p T) (2 * n%:R).
Proof.
move=> hkn ha hT hc.
apply: deformation_sum_support=> i; rewrite mem_index_iota=> /andP [hki hin].
have hK x (t : R) : spt p T x -> 0 < u k (x + a) -> 0 <= t <= 1 ->
    tube (spt p T) (2 * n%:R) ((1 - t) *: g i a x + t *: g i.+1 a x).
  move=> hx hu ht; apply: deformation_tube_member hn hx _.
  exact: deformation_segment_displacement hki hin hu ha ht.
exact: (deformation_step_support hkn hki hin hT
  (deformation_tube_compact hc) hK).
Qed.

(** Source for [deformation_support_positive]: the conclusions (4) and
    the inclusions of (5) of Federer 4.2.9, p. 406, at eps = 1, for
    m = j + 1 <= n and a in A:
      spt P u spt S c {x : dist(x, spt T) <= 2 n},
      spt dP u spt Q c {x : dist(x, spt dT) <= 2 n},
      spt P c W'_m, spt dP c W'_(m-1). *)
Theorem deformation_support_positive j a (T : C j.+1) : (j < n)%N ->
  cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  [/\ spt j.+1 (deformation_skeleton_part a T) `|`
        spt j.+2 (deformation_homotopy_part a T) `<=`
        tube (spt j.+1 T) (2 * n%:R),
    spt j (bd j (deformation_skeleton_part a T)) `|`
        spt j.+1 (deformation_boundary_part a T) `<=`
        tube (spt j (bd j T)) (2 * n%:R),
    spt j.+1 (deformation_skeleton_part a T) `<=` cubical_skeleton n j.+1 &
    spt j (bd j (deformation_skeleton_part a T)) `<=` cubical_skeleton n j].
Proof.
move=> hjn ha hTa hBa.
have hT := deformation_current_admissible hn hTa hBa.
have hBw := deformation_boundary_admissible hn hBa.
have hcT : compact [set x : XT | spt j.+1 T x] := hTa.1.2.
have hcB : compact [set x : XT | spt j (bd j T) x] := hBa.1.2.
have hBT : tube (spt j (bd j T)) (2 * n%:R) `<=` tube (spt j.+1 T) (2 * n%:R).
  apply: euclidean_closed_support_tube_mono=> // x hx.
  exact: current_boundary_support_subset hx.
have hjn' : (j <= n)%N := ltnW hjn.
have hP1 : spt j.+1 (deformation_push j.+1 j.+1 a T) `<=`
    tube (spt j.+1 T) (2 * n%:R) `&` cubical_skeleton n j.+1.
  have hK x : spt j.+1 T x -> 0 < u j.+1 (x + a) ->
      (tube (spt j.+1 T) (2 * n%:R) `&` cubical_skeleton n j.+1)
        (g j.+1 a x).
    move=> hx hu; split.
      apply: deformation_tube_member hn hx _.
      exact: deformation_map_displacement (leqnn _) (leqW hjn) hu ha.
    exact: deformation_map_skeleton (leqnn _) hjn hu.
  exact: (deformation_push_support hjn (leqnn _) (leqW hjn) hT
    (deformation_skeleton_tube_compact hcT) hK).
have hP2 : spt j.+1 (deformation_step j j a (bd j T)) `<=`
    tube (spt j (bd j T)) (2 * n%:R) `&` cubical_skeleton n j.+1.
  have hK x (t : R) : spt j (bd j T) x -> 0 < u j (x + a) -> 0 <= t <= 1 ->
      (tube (spt j (bd j T)) (2 * n%:R) `&` cubical_skeleton n j.+1)
        ((1 - t) *: g j a x + t *: g j.+1 a x).
    move=> hx hu ht; split.
      apply: deformation_tube_member hn hx _.
      exact: deformation_segment_displacement (leqnn _) hjn' hu ha ht.
    exact: deformation_segment_skeleton t hjn hu.
  exact: (deformation_step_support hjn' (leqnn _) hjn' hBw
    (deformation_skeleton_tube_compact hcB) hK).
have hP : spt j.+1 (deformation_skeleton_part a T) `<=`
    tube (spt j.+1 T) (2 * n%:R) `&` cubical_skeleton n j.+1.
  rewrite /deformation_skeleton_part.
  apply: deformation_support_sub hP1 _ => x /hP2 [hx1 hx2].
  by split; [exact: hBT hx1|exact: hx2].
have hdP : spt j (bd j (deformation_skeleton_part a T)) `<=`
    tube (spt j (bd j T)) (2 * n%:R) `&` cubical_skeleton n j.
  rewrite (deformation_skeleton_part_boundary hn hjn hTa hBa).
  have hK x : spt j (bd j T) x -> 0 < u j (x + a) ->
      (tube (spt j (bd j T)) (2 * n%:R) `&` cubical_skeleton n j) (g j a x).
    move=> hx hu; split.
      apply: deformation_tube_member hn hx _.
      exact: deformation_map_displacement (leqnn _) (leqW hjn') hu ha.
    exact: deformation_map_skeleton (leqnn _) hjn' hu.
  exact: (deformation_push_support hjn' (leqnn _) (leqW hjn') hBw
    (deformation_skeleton_tube_compact hcB) hK).
have hS : spt j.+2 (deformation_homotopy_part a T) `<=`
    tube (spt j.+1 T) (2 * n%:R).
  exact (deformation_chain_support_tube hjn ha hT hcT).
have hQ : spt j.+1 (deformation_boundary_part a T) `<=`
    tube (spt j (bd j T)) (2 * n%:R).
  exact (deformation_chain_support_tube hjn' ha hBw hcB).
split.
- by move=> x [/hP []|/hS].
- by move=> x [/hdP []|/hQ].
- by move=> x /hP [].
- by move=> x /hdP [].
Qed.

(** Source for [deformation_support_zero]: the conclusions (4) and (5)
    of Federer 4.2.9, p. 406, at eps = 1, in case m = 0 and a in A:
    spt P u spt S c {x : dist(x, spt T) <= 2 n} and spt P c W'_0. *)
Theorem deformation_support_zero a (T : C 0%N) : cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u 0 (x + a)) T ->
  spt 0%N (deformation_skeleton_part_zero a T) `|`
    spt 1%N (deformation_homotopy_part a T) `<=`
    tube (spt 0%N T) (2 * n%:R) /\
  spt 0%N (deformation_skeleton_part_zero a T) `<=` cubical_skeleton n 0.
Proof.
move=> ha hTa.
have hT : is_admissible_current (v 0 a) T.
  exact: deformation_degree_admissible hn (leqnn _) hTa.
have hcT : compact [set x : XT | spt 0%N T x] := hTa.1.2.
have hP : spt 0%N (deformation_skeleton_part_zero a T) `<=`
    tube (spt 0%N T) (2 * n%:R) `&` cubical_skeleton n 0.
  have hK x : spt 0%N T x -> 0 < u 0 (x + a) ->
      (tube (spt 0%N T) (2 * n%:R) `&` cubical_skeleton n 0) (g 0 a x).
    move=> hx hu; split.
      apply: deformation_tube_member hn hx _.
      exact: deformation_map_displacement (leqnn _) (leq0n _) hu ha.
    exact: deformation_map_skeleton (leqnn _) (leq0n _) hu.
  exact: (deformation_push_support (leq0n n) (leqnn _) (leq0n _) hT
    (deformation_skeleton_tube_compact hcT) hK).
have hS : spt 1%N (deformation_homotopy_part a T) `<=`
    tube (spt 0%N T) (2 * n%:R).
  exact (deformation_chain_support_tube (leq0n n) ha hT hcT).
split; last by move=> x /hP [].
by move=> x [/hP []|/hS].
Qed.
End DeformationTheoremSupport.
