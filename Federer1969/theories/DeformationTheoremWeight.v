(** Federer (1969), 4.2.9, pp. 406-407: the weights and the maps of the
    proof of the deformation theorem.  For a translation vector a of R^n
    and k <= n let
      v_k(x) = u_k(x + a)/n,   g_i(x) = sigma_i(x + a) for i <= n,
      g_(n+1)(x) = x,
    where u_k and sigma_i are the functions of 4.2.6, p. 403.  Federer's
    weights are v = (u_m o tau_a)/n and w = (u_(m-1) o tau_a)/n, his maps
    are sigma_i o tau_a, and the last deformation chains S_n, Q_n end at
    sigma_n, the identity; here g_(n+1) is that identity, so that all
    chains S_i, Q_i are deformations from g_i to g_(i+1).  Proved: v_k is
    an admissible weight in the sense of 4.2.2, p. 397, v_k <= v_i for
    k <= i, and g_i is v_k admissible for k <= i <= n + 1 ("sigma_i o
    tau_a ... are v admissible", p. 406), by the estimates
    ||D sigma_i(x)|| <= (i + 1)/u_i(x) <= n/u_j(x) for j <= i < n of
    4.2.6, p. 404 (p. 406); the displacement bound
    |g_(i+1)(x) - g_i(x)| <= n^(1/2) for a in A = [-1, 1]^n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct HomSpaceTopology
  EuclideanHomOperator LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic EuclideanLebesgueDimensions EuclideanLebesgueTranslation
  CurrentCompactMajorantApproximationUP EuclideanCoordinateMetric
  EuclideanCubeRadius CubicalSkeleton CubicalRetraction
  CubicalRetractionLipschitz CubicalRetractionDifferential
  CubicalRetractionComposition
  CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationIndependenceWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheoremWeight.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Implicit Types (x y a b : X) (i k : nat).

(** Source for [cubical_retraction_weight_le]: u_k <= u_i whenever
    k <= i, by u_m <= u_(m+1) for m < n and u_m = 1 for m >= n, Federer
    4.2.6, pp. 403-404, as used in 4.2.9, p. 406 ("n/u_j(x) for
    j <= i < n"). *)
Lemma cubical_retraction_weight_le k i x : (k <= i)%N -> u k x <= u i x.
Proof.
elim: i=> [|i ih]; first by rewrite leqn0=> /eqP ->.
rewrite leq_eqVlt=> /orP [/eqP -> //|]; rewrite ltnS=> hki.
apply: le_trans (ih hki) _.
have [hin|hni] := ltnP i n; first exact: federer_4_2_6_weight_succ.
have [_ h1] := andP (federer_4_2_6_weight_bounds i x).
suff -> : u i.+1 x = 1 by [].
by rewrite /cubical_retraction_weight ltnNge (leq_trans hni (leqnSn i)).
Qed.

(** Source for [cubical_retraction_identity]: sigma_n is the identity,
    Federer 4.2.6, p. 403 ("We let u_n(x) = 1 and sigma_n(x) = x"). *)
Lemma cubical_retraction_identity x : sigma n x = x.
Proof.
have hsk : cubical_skeleton n n x by rewrite federer_4_2_5_skeleton /= subnn.
by have [_ ->] := federer_4_2_6_skeleton_fixed (leqnn n) hsk.
Qed.

(** Source for [deformation_weight]: the weight v_k = (u_k o tau_a)/n of
    Federer 4.2.9, p. 406 (v for k = m and w for k = m - 1). *)
Definition deformation_weight k a x : R := u k (x + a) / n%:R.

(** Source for [deformation_map]: the maps sigma_i o tau_a of Federer
    4.2.9, p. 406, for i <= n, and the identity sigma_n for i = n + 1
    (the end map of S_n and Q_n, p. 407). *)
Definition deformation_map i a x : X :=
  if (i <= n)%N then sigma i (x + a) else x.

Local Notation v := deformation_weight.
Local Notation g := deformation_map.

(** Source for [deformation_weight_ge0]: supporting lemma for the
    weights v and w of Federer 4.2.9, p. 406: v_k >= 0, since
    0 <= u_k <= 1 (4.2.6, p. 403). *)
Lemma deformation_weight_ge0 k a x : 0 <= v k a x.
Proof.
rewrite /v divr_ge0 ?ler0n //.
by have /andP [] := federer_4_2_6_weight_bounds k (x + a).
Qed.

(** Source for [deformation_weight_le]: v_k <= v_i for k <= i, from
    u_k <= u_i, Federer 4.2.6, p. 404, used in 4.2.9, p. 406. *)
Lemma deformation_weight_le k i a x : (k <= i)%N -> v k a x <= v i a x.
Proof.
move=> hki; rewrite /v; apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
exact: cubical_retraction_weight_le.
Qed.

(** Source for [deformation_weight_admissible]: v_k = (u_k o tau_a)/n
    is nonnegative and Lipschitzian, Lip(u_k) <= 1 by 4.2.6, p. 403;
    it is an admissible weight of 4.2.2, p. 397, as used in Federer
    4.2.9, p. 406. *)
Lemma deformation_weight_admissible k a : is_admissible_weight (v k a).
Proof.
split; first exact: deformation_weight_ge0.
exists 1; split=> //; split=> // x y _ _.
rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
have hL := federer_4_2_6_weight_lipschitz k (x + a) (y + a).
have e : x + a - (y + a) = x - y by rewrite opprD addrACA subrr addr0.
rewrite e in hL.
have hn : `|(n%:R : R)^-1| <= 1.
  rewrite ger0_norm ?invr_ge0 ?ler0n //.
  have [->|hn] := posnP n; first by rewrite invr0 ler01.
  by rewrite invf_le1 ?ltr0n // ler1n.
rewrite /v -mulrBl normrM.
apply: le_trans (ler_wpM2r (normr_ge0 _) hL) _.
by apply: ler_piMr=> //; exact: inner_norm_nonnegative.
Qed.

(** Source for [deformation_weight_top]: v_n = 1/n, since u_n = 1,
    Federer 4.2.6, p. 403. *)
Lemma deformation_weight_top a x : v n a x = n%:R^-1.
Proof. by rewrite /v cubical_retraction_weight_full mul1r. Qed.

(** Source for [deformation_map_lower]: g_i = sigma_i o tau_a for
    i <= n, Federer 4.2.9, p. 406. *)
Lemma deformation_map_lower i a x : (i <= n)%N -> g i a x = sigma i (x + a).
Proof. by move=> hi; rewrite /g hi. Qed.

(** Source for [deformation_map_top]: g_n = sigma_n o tau_a = tau_a,
    Federer 4.2.6, p. 403, and 4.2.9, p. 407. *)
Lemma deformation_map_top a : g n a = fun x => x + a.
Proof.
by apply: funext=> x;
  rewrite deformation_map_lower // cubical_retraction_identity.
Qed.

(** Source for [deformation_map_last]: g_(n+1) = sigma_n, the
    identity, the end map of S_n and Q_n in Federer 4.2.9, p. 407. *)
Lemma deformation_map_last a : g n.+1 a = fun x => x.
Proof. by apply: funext=> x; rewrite /g ltnn. Qed.

(** Source for [deformation_translation_lipschitz]: supporting lemma
    for Federer 4.2.9, p. 406 (sigma_n o tau_a = tau_a must be
    admissible in the sense of 4.2.2, p. 397): a translation is
    Lipschitzian with constant 1 on every subset. *)
Lemma deformation_translation_lipschitz (A : set X) b :
  @is_metric_lipschitz R XT XT A (fun x => x + b).
Proof.
exists 1; split=> //; split=> // x y _ _.
rewrite !real_norm_metric_distanceE mul1r.
by rewrite opprD addrACA subrr addr0.
Qed.

(** Source for [deformation_identity_operator_norm]: supporting lemma
    for Federer 4.2.9, p. 406 (the condition ||Df|| <= 1/v of 4.2.2,
    p. 397, for translations): the identity linear map has operator norm
    at most 1. *)
Lemma deformation_identity_operator_norm :
  euclidean_operator_norm (hom_of_linear (@idfun X)) <= 1.
Proof.
apply: hom_operator_norm_least=> [//|h].
by rewrite hom_of_linearE mul1r.
Qed.

(** Source for [deformation_translation_differential]: supporting
    lemma for Federer 4.2.9, p. 406 (admissibility of translations in
    the sense of 4.2.2, p. 397): a translation has the identity as
    differential at every interior point of its domain. *)
Lemma deformation_translation_differential (A : set X) b x :
  norm_domain_interior NX A x ->
  has_norm_differential NX NX A (fun y => y + b) x
    (hom_of_linear (@idfun X)).
Proof.
move=> hx; constructor=> //.
- by exists 1; split=> // h; rewrite hom_of_linearE mul1r.
- move=> e he; exists 1; split=> // h _ _.
  rewrite hom_of_linearE /=.
  have -> : x + h + b - (x + b) - h = 0.
    by rewrite opprD addrACA subrr addr0 addrAC addrK subrr.
  rewrite (inner_norm0 (@euclidean_inner_productP R n)).
  by apply: mulr_ge0; [exact: ltW|exact: inner_norm_nonnegative].
Qed.

(** Source for [deformation_translation_admissible]: every translation,
    in particular sigma_n o tau_a = tau_a and the identity sigma_n, is
    v_n admissible: it is Lipschitzian, maps bounded sets onto bounded
    sets and ||D tau_b|| = 1 <= n = 1/v_n, Federer 4.2.2, p. 397, and
    4.2.9, p. 406. *)
Lemma deformation_translation_admissible a b : (0 < n)%N ->
  @is_admissible_function R n n (v n a) (fun x => x + b).
Proof.
move=> hn; split.
- exact: metric_lipschitz_is_local (deformation_translation_lipschitz _ b).
- move=> c; exists (c + NX b)=> x _ hx.
  apply: le_trans (inner_norm_triangle (@euclidean_inner_productP R n) x b) _.
  by rewrite lerD2r.
- apply: (@measure_almost_everywhere_mono R _ _
    (euclidean_lebesgue_is_measure R n) setT); last first.
    by rewrite /measure_almost_everywhere setCT;
      exact: measure_empty (euclidean_lebesgue_is_measure R n).
  move=> x _ hx; exists (hom_of_linear (@idfun X)); split.
    apply: deformation_translation_differential.
    exact: (admissible_domain_interior (deformation_weight_admissible n a)).
  apply: le_trans deformation_identity_operator_norm _.
  by rewrite deformation_weight_top invrK ler1n.
Qed.

(** Source for [deformation_translation_almost]: supporting lemma for
    Federer 4.2.9, p. 406: the image of an L^n almost everywhere
    property under the translation tau_a holds L^n almost everywhere
    (L^n is translation invariant, 2.7.16, p. 135). *)
Lemma deformation_translation_almost (P : set X) a :
  measure_almost_everywhere (@euclidean_lebesgue_measure R n) P ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R n)
    [set x | P (x + a)].
Proof.
rewrite /measure_almost_everywhere=> hP.
have e : ~` [set x | P (x + a)] = [set - a + y | y in ~` P].
  apply/seteqP; split=> [x hx|_ [y hy <-]] /=.
    by exists (x + a)=> //; rewrite [x + a]addrC addKr.
  by rewrite addrAC addNr add0r.
rewrite e.
have := @euclidean_lebesgue_translation R n (- a) (~` P).
by rewrite hP.
Qed.

(** Source for [deformation_retraction_admissible]: for i < n the map
    sigma_i o tau_a is v_i admissible: it is locally Lipschitzian on
    {u_i o tau_a > 0}, maps bounded sets onto bounded sets because
    |sigma_i(y) - y| <= n^(1/2), and
    ||D sigma_i(x + a)|| <= (i + 1)/u_i(x + a) <= n/u_i(x + a) for L^n
    almost all x, Federer 4.2.6, pp. 403-404, as used in 4.2.9, p. 406. *)
Lemma deformation_retraction_admissible i a : (0 < n)%N -> (i < n)%N ->
  @is_admissible_function R n n (v i a) (fun x => sigma i (x + a)).
Proof.
move=> hn hi.
have hn0 : (0 : R) < n%:R by rewrite ltr0n.
have hW x : admissible_domain (v i a) x -> 0 < u i (x + a).
  by rewrite /admissible_domain /= /v pmulr_lgt0 // invr_gt0.
split.
- apply: (@metric_local_lipschitz_composition R XT XT XT _
    [set y | 0 < u i y] (fun x => x + a) (sigma i) hW).
    exact: metric_lipschitz_is_local (deformation_translation_lipschitz _ a).
  exact: federer_4_2_6_retraction_locally_lipschitz.
- move=> c; exists (Num.sqrt n%:R + (c + NX a))=> x hx hxc.
  have hd := federer_4_2_6_retraction_displacement (hW x hx).
  have := inner_norm_triangle (@euclidean_inner_productP R n)
    (sigma i (x + a) - (x + a)) (x + a).
  rewrite subrK=> htri; apply: le_trans htri _.
  apply: lerD=> //.
  apply: le_trans (inner_norm_triangle (@euclidean_inner_productP R n) x a) _.
  by rewrite lerD2r.
- have hD := deformation_translation_almost a
    (@federer_4_2_6_retraction_differential R n i (ltnW hi)).
  apply: (@measure_almost_everywhere_mono R _ _
    (euclidean_lebesgue_is_measure R n) _ _ _ hD)=> x [L [hL hb]] hx.
  exists L; split.
    constructor.
    + exact: (admissible_domain_interior (deformation_weight_admissible i a)).
    + exact: (norm_differential_bounded hL).
    + move=> e he; have [d [hd hrem]] := norm_differential_remainder hL he.
      exists d; split=> // h hxh hh.
      have := hrem h; rewrite addrAC; apply=> //.
      exact: hW.
  apply: le_trans hb _.
  rewrite /v invf_div; apply: ler_wpM2r; first by rewrite invr_ge0;
    have /andP [] := federer_4_2_6_weight_bounds i (x + a).
  by rewrite nat1r ler_nat.
Qed.

(** Source for [deformation_map_admissible]: g_i is v_k admissible for
    k <= i <= n + 1 and k <= n: "sigma_i o tau_a ... are v admissible
    for m <= i <= n" and "w admissible for m - 1 <= i <= n", Federer
    4.2.9, p. 406, by 4.2.2, p. 398 (smaller weights): g_i is v_i
    admissible for i < n, and g_n = tau_a, g_(n+1) = identity are v_n
    admissible. *)
Theorem deformation_map_admissible k i a : (0 < n)%N -> (k <= n)%N ->
  (k <= i)%N -> (i <= n.+1)%N ->
  @is_admissible_function R n n (v k a) (g i a).
Proof.
move=> hn hkn hki hi.
have hsmall j : (k <= j)%N -> @is_admissible_function R n n (v j a) (g i a) ->
    @is_admissible_function R n n (v k a) (g i a).
  move=> hkj; apply: (@admissible_function_smaller_weight R n n (v j a)).
  - exact: deformation_weight_admissible.
  - by move=> x; apply: deformation_weight_le.
have [hin|hni] := ltnP i n.
  apply: (hsmall i hki).
  have -> : g i a = fun x => sigma i (x + a).
    by apply: funext=> x; rewrite deformation_map_lower // ltnW.
  exact: deformation_retraction_admissible.
apply: (hsmall n hkn).
have [->|hne] := eqVneq i n.
  by rewrite deformation_map_top; exact: deformation_translation_admissible.
have -> : i = n.+1 by apply/eqP; rewrite eqn_leq hi ltn_neqAle eq_sym hne hni.
rewrite deformation_map_last.
have -> : (fun x : X => x) = (fun x => x + 0).
  by apply: funext=> x; rewrite addr0.
exact: deformation_translation_admissible.
Qed.

(** Source for [deformation_map_step_displacement]:
    |g_(i+1)(x) - g_i(x)| <= n^(1/2) for i <= n, u_i(x + a) > 0 and a in
    A = [-1, 1]^n, since sigma_i = sigma_i o sigma_(i+1) and
    |sigma_i(y) - y| <= n^(1/2), Federer 4.2.6, pp. 403-404; Federer
    4.2.9, p. 407, uses the weaker bound n. *)
Lemma deformation_map_step_displacement i a x :
  (i <= n)%N -> 0 < u i (x + a) -> cubical_unit_cube a ->
  NX (g i.+1 a x - g i a x) <= Num.sqrt n%:R.
Proof.
move=> hin hu ha.
have [hi|] := ltnP i n; last first.
  move=> hni; have ein : i = n by apply/eqP; rewrite eqn_leq hin hni.
  rewrite ein deformation_map_last deformation_map_top opprD addrA subrr add0r.
  rewrite (inner_normN (@euclidean_inner_productP R n)) -[X in _ <= X]mulr1.
  by apply: euclidean_coordinate_cube_norm_bound=> [|j];
    [exact: ler01|exact: ha].
rewrite deformation_map_lower // deformation_map_lower //.
have [hpos <-] := federer_4_2_6_retraction_compose hi hu.
rewrite -(inner_normN (@euclidean_inner_productP R n)) opprB.
exact: federer_4_2_6_retraction_displacement.
Qed.

End DeformationTheoremWeight.
