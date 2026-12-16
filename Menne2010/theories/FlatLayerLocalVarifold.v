(** Menne (2010), 3.1, p. 379. Suppose a ∈ R^{n+m}, 0 < r < ∞,
    T ∈ G(n+m, n) and μ is a stationary integral n varifold in B_r(a)
    with T_x μ = T for μ almost all x ∈ B_r(a). Then T^⊥(spt μ) is
    discrete and closed in T^⊥(B_r(a)), and for every x ∈ spt μ

        y ∈ B_r(a), y − x ∈ T  imply  θ^n(μ, y) = θ^n(μ, x) ∈ N;

    hence μ⌞S_x = θ^n(μ, x) H^n⌞S_x whenever x ∈ B_r(a), where
    S_x = {y ∈ B_r(a) : y − x ∈ T}.

    The varifold in B_r(a) is a varifold V in the open ball U
    ([allard_local_varifold]) belonging to IV_n(U)
    ([is_local_integral_varifold]); μ is its weight, spt μ is the part
    of the support of the weight in U, and T^⊥ is [x ↦ x − T x]. The
    dimensions are n = k and m = l. Stationarity is ‖δV‖(U) = 0. The
    condition T_x μ = T for μ almost all x is read as S = T for V almost
    all (x, S); for integral varifolds these agree by Allard 3.5(1)(b).
    The value θ^n(μ, y) ∈ N is the density of 2.10.19 of Federer. The
    hypothesis 0 < r of 3.1 is not needed and is omitted.

    The proof applies the version of 3.1 for varifolds in R^{n+m}
    ([menne_3_1_stationary_ball]) to the parts of V over the closed balls
    B̄(a, ρ), ρ < r, which are integral varifolds in R^{n+m} by
    [allard_local_integral_cut], stationary in B_ρ(a) by
    [allard_local_total_first_variationE], and whose weights agree with
    μ on B_ρ(a). The assertions on B_r(a) follow by letting ρ tend to r;
    the passage to the limit of μ⌞S_x uses Federer 2.1.5(1). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  MetricDensities PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurePushforward MeasureRestriction MeasureSupport HausdorffMeasure
  HausdorffClosedCoverAgreement
  BorelRegularMeasureUP RegularMeasureUP RadonMeasureUP RadonBorelRegularity MeasureScaleIntegral
  MeasureScaleBorelRegular RegularMeasureContinuity
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds
  AllardFirstVariationFunctional
  AllardRectifiableSeries AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralCut.
From Menne2010 Require Import FlatLayerLocalMeasures FlatLayerStationaryBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerLocalVarifold.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation GB := (grassmann_bundle R (k+l) k).
Local Notation pi := (@grassmann_bundle_point R (k+l) k).
Local Notation H := (@hausdorff_measure R X k).
Variables (T : projection_grassmann R (k+l) k) (a : X) (r : R).
Local Notation U := [set x : X | mdist a x < r].
Local Notation B rho := [set x : X | mdist a x < rho].
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R (k+l) k U V).
Local Notation S := (measure_support mu).
Local Notation proj := (set_val T : Hom (E (k+l)) (E (k+l))).
Local Notation normal := (fun x : X => (x-proj x : X)).
Local Notation cball rho := (@metric_closed_ball R X a rho).
Local Notation cut rho := (@allard_local_base_cut R (k+l) k U V (cball rho)).
Local Notation slice x := (U `&` [set z : X | proj (z-x) = z-x]).
Local Notation density := (metric_density k).

Hypothesis integral_V : @is_local_integral_varifold R (k+l) k U V.
Hypothesis stationary_V : @allard_local_total_first_variation R (k+l) k U V U = 0%E.
Hypothesis plane_V : V [set w : L | (set_val w).2 <> T] = 0%E.

Let is_V : @allard_local_varifold R (k+l) k U V := integral_V.1.

Let measure_V : is_measure V := is_V.1.

Let measure_mu : is_measure mu.
Proof.
exact: (measure_pushforward_is_measure _ (measure_pushforward_is_measure _ measure_V)).
Qed.

Let open_ball rho : open (B rho) := @metric_open_ball_open R X a rho.

Let cball_U rho : rho < r -> cball rho `<=` U.
Proof. by move=> rho_r x hx; exact: le_lt_trans hx rho_r. Qed.

Let ball_interior rho : B rho `<=` interior (cball rho).
Proof.
have sub : B rho `<=` cball rho by move=> y hy; exact: ltW.
by move=> x hx; exact: (filterS sub (open_nbhs_nbhs (conj (@open_ball rho) hx))).
Qed.

(** The part of V over B̄(a, ρ) is an integral varifold in R^{n+m},
    stationary in B_ρ(a), with tangent plane T almost everywhere over
    B_ρ(a), and its weight agrees with μ on subsets of B_ρ(a). *)
Local Lemma cut_properties rho : rho < r ->
  [/\ is_integral_varifold (cut rho), is_stationary_in (cut rho) (B rho),
    measure_almost_everywhere_on (cut rho) (pi @^-1` B rho) [set z | z.2 = T] &
    forall A : set X, A `<=` B rho -> varifold_weight (cut rho) A = mu A].
Proof.
move=> rho_r.
have compact_C := @euclidean_closed_metric_ball_compact R (k+l) a rho.
have open_U := @open_ball r.
have is_cut := allard_local_base_cut_varifold is_V compact_C (cball_U rho_r).
split.
- exact: allard_local_integral_cut open_U compact_C (cball_U rho_r) integral_V.
- rewrite /is_stationary_in.
  rewrite -(allard_local_total_first_variationE is_V compact_C (cball_U rho_r)
    (@ball_interior rho)).
  apply/le_anti/andP; split; last first.
    exact: (measure_nonnegative (allard_local_total_first_variation_is_measure is_V)).
  rewrite -stationary_V.
  apply: (measure_mono (allard_local_total_first_variation_is_measure is_V)).
  by move=> x hx; exact: lt_trans hx rho_r.
- rewrite /measure_almost_everywhere_on.
  apply/le_anti/andP; split; last exact: (measure_nonnegative (varifold_measure is_cut)).
  rewrite -plane_V /allard_local_base_cut /allard_local_compact_cut /measure_pushforward
    /measure_restrict.
  by apply: (measure_mono measure_V)=> w [_ [_ different]].
- move=> A A_B; rewrite /local_varifold_weight !varifold_weightE.
  apply: allard_local_base_cut_agreement=> z hz.
  by apply: ltW; exact: A_B.
Qed.

Local Notation projected := (normal @` (U `&` S)).
Local Notation projected_in rho := (normal @` (B rho `&` S)).
Local Notation slice_in rho x := (B rho `&` [set z : X | proj (z-x) = z-x]).

(** The conclusions of 3.1 for the part of μ in B_ρ(a), ρ < r. *)
Local Lemma cut_conclusions rho : 0 < rho -> rho < r ->
  [/\ (exists H0 : set X, closed H0 /\ projected_in rho = (normal @` B rho) `&` H0),
    (forall y, projected_in rho y ->
      exists W : set X, [/\ open W, W y & W `&` projected_in rho = [set y]]) &
    forall x, B rho x -> exists m : nat,
      [/\ (S x <-> (0 < m)%N),
        (forall z, slice_in rho x z ->
          partial_function_graph (density mu) z (m%:R)%:E) &
        forall A : set X, A `<=` slice_in rho x -> mu A = ((m%:R)%:E * H A)%E]].
Proof.
move=> rho0 rho_r.
have [integral_cut stationary_cut plane_cut agree] := cut_properties rho_r.
have [closed_rho discrete_rho masses] := @menne_3_1_stationary_ball R k l (cut rho) T a rho
  integral_cut rho0 stationary_cut plane_cut.
have measure_cut : is_measure (varifold_weight (cut rho)).
  exact: (allard_3_1 integral_cut.1).1.
have local x : B rho x ->
    (measure_support (varifold_weight (cut rho)) x <-> S x) /\
    (forall c, partial_function_graph (density (varifold_weight (cut rho))) x c <->
      partial_function_graph (density mu) x c).
  move=> hx.
  exact: (@menne_flat_layer_local_measure_values R X k _ mu (B rho) x measure_cut measure_mu
    (@open_ball rho) hx agree).
have same : B rho `&` measure_support (varifold_weight (cut rho)) = B rho `&` S.
  by apply/seteqP; split=> x [hx sx]; split=> //; apply/(local x hx).1.
rewrite same in closed_rho discrete_rho.
split=> // x hx.
have [m [support_m density_m mass_m]] := masses x hx.
exists m; split.
- by rewrite -(local x hx).1.
- by move=> z hz; apply/((local z hz.1).2 _).1; exact: density_m.
- by move=> A A_slice; rewrite -agree; [exact: mass_m | move=> z /A_slice []].
Qed.

Local Lemma radius_between (x z : X) : U x -> U z ->
  exists rho, [/\ 0 < rho, rho < r, B rho x & B rho z].
Proof.
move=> hx hz; pose M := Num.max (mdist a x) (mdist a z).
have M0 : 0 <= M by rewrite le_max mdist_ge0.
have xM : mdist a x <= M by rewrite le_max lexx.
have zM : mdist a z <= M by rewrite le_max lexx orbT.
have Mr : M < r by rewrite gt_max hx hz.
by exists ((M+r)/2); split; rewrite /=; lra.
Qed.

Local Lemma slice_self (x : X) : proj (x-x) = x-x.
Proof. by rewrite subrr; have := linear0 (hom_as_linear proj); rewrite hom_as_linearE. Qed.

(** The integer density at x is attained at every point of the slice
    through x. *)
Local Lemma slice_point (x z : X) : U x -> slice x z -> exists m : nat,
  [/\ (S x <-> (0 < m)%N), partial_function_graph (density mu) x (m%:R)%:E &
    partial_function_graph (density mu) z (m%:R)%:E].
Proof.
move=> hx [hz plane].
have [rho [rho0 rho_r Bx Bz]] := radius_between hx hz.
have [_ _ masses] := cut_conclusions rho0 rho_r.
have [m [support_m density_m _]] := masses x Bx.
exists m; split=> //; first exact: density_m (conj Bx (slice_self x)).
exact: density_m (conj Bz plane).
Qed.

(** The support of μ in B_r(a) is a union of slices. *)
Local Lemma support_saturated (x z : X) : U x -> S x -> slice x z -> S z.
Proof.
move=> hx sx [hz plane].
have [m [support_m density_x density_z]] := slice_point hx (conj hz plane).
have [m' [support_m' density_z' _]] := slice_point hz (conj hz (slice_self z)).
have := partial_function_single_valued density_z' density_z.
move=> /eqP; rewrite eqe eqr_nat => /eqP same.
rewrite same in support_m'.
by apply/support_m'; exact/support_m.
Qed.

Let projD (x y : X) : proj (x+y) = proj x + proj y.
Proof. by have := linearD (hom_as_linear proj) x y; rewrite !hom_as_linearE. Qed.

Let projN (x : X) : proj (-x) = - proj x.
Proof. by have := linearN (hom_as_linear proj) x; rewrite !hom_as_linearE. Qed.

Let projK (x : X) : proj (proj x) = proj x.
Proof. by have idem := orthogonal_projector_idempotent (projection_grassmannP T); exact: idem. Qed.

Local Lemma zmod_shift (V0 : zmodType) (x y p q : V0) :
  x+((y-q)-(x-p))-y = p-q.
Proof.
by rewrite opprB (addrC (y-q)) addrA (addrC x) subrK addrCA (addrC y) addrK.
Qed.

(** The point u + (T^⊥ z − T^⊥ u) lies on the slice through z, and its
    distance from u equals |T^⊥ z − T^⊥ u|. *)
Local Lemma slice_transport (u z : X) :
  [/\ normal (u+(normal z-normal u)) = normal z,
    proj ((u+(normal z-normal u))-z) = (u+(normal z-normal u))-z &
    mdist u (u+(normal z-normal u)) = mdist (normal u) (normal z)].
Proof.
have difference : (u+(normal z-normal u))-z = proj u-proj z by exact: zmod_shift.
have shift : u+(normal z-normal u) = z+(proj u-proj z).
  by rewrite -[X in X = _](subrK z) difference addrC.
split.
- rewrite /= shift projD projD projN !projK.
  by rewrite [proj z + _]addrC opprD addrA addrK.
- by rewrite difference projD projN !projK.
- by rewrite /= !inner_metric_distanceE opprD addrA subrr add0r opprB.
Qed.

Let weightE (Y : set X) : mu Y = V [set w : L | Y (set_val w).1].
Proof. by []. Qed.

(** If |T^⊥ z − T^⊥ u| < ρ − |u − a|, then T^⊥ z ∈ T^⊥(B_ρ(a) ∩ spt μ). *)
Local Lemma projected_local (u z : X) rho : rho < r -> mdist a u < rho -> U z -> S z ->
  mdist (normal u) (normal z) < rho - mdist a u -> projected_in rho (normal z).
Proof.
move=> rho_r au Uz Sz close.
have [same plane distance] := slice_transport u z.
have Bw : B rho (u+(normal z-normal u)).
  rewrite /=; apply: (le_lt_trans (metric_triangle a u _)).
  by rewrite distance; lra.
exists (u+(normal z-normal u)) => //; split=> //.
by apply: (support_saturated Uz Sz); split=> //; exact: lt_trans Bw rho_r.
Qed.

Local Lemma radius_middle (u : X) : U u ->
  [/\ 0 < (mdist a u + r) / 2, (mdist a u + r) / 2 < r & mdist a u < (mdist a u + r) / 2].
Proof. by move=> /= au; have := mdist_ge0 a u; split; lra. Qed.

(** Source for [menne_3_1]: Menne (2010), 3.1, p. 379. Both conclusions:
    T^⊥(spt μ) is closed in T^⊥(B_r(a)) and discrete; the density is an
    integer constant along each slice S_x, and μ⌞S_x = θ^n(μ, x) H^n⌞S_x. *)
Theorem menne_3_1 :
  [/\ (exists H0 : set X, closed H0 /\ projected = (normal @` U) `&` H0),
    (forall y, projected y ->
      exists W : set X, [/\ open W, W y & W `&` projected = [set y]]) &
    forall x, U x -> exists m : nat,
      [/\ (S x <-> (0 < m)%N),
        (forall z, slice x z -> partial_function_graph (density mu) z (m%:R)%:E) &
        forall A : set X, A `<=` slice x -> mu A = ((m%:R)%:E * H A)%E]].
Proof.
split.
- exists (closure projected); split; first exact: closed_closure.
  apply/seteqP; split.
    move=> _ [u [Uu Su] <-]; split; first by exists u.
    by apply: subset_closure; exists u.
  move=> _ [[u Uu <-] closure_u].
  have [rho0 rho_r au] := radius_middle Uu.
  set rho := (mdist a u + r) / 2 in rho0 rho_r au *.
  have [[H0 [closed_H0 rel_H0]] _ _] := cut_conclusions rho0 rho_r.
  have near_u : closure (projected_in rho) (normal u).
    move=> N nbhs_N.
    have ball_u : nbhs (normal u) [set v : X | mdist (normal u) v < rho - mdist a u].
      apply: open_nbhs_nbhs; split; first exact: metric_open_ball_open.
      by rewrite /= mdistxx; lra.
    have [_ [[z [Uz Sz] <-] [Nz close]]] := closure_u _ (filterI nbhs_N ball_u).
    by exists (normal z); split=> //; exact: projected_local rho_r au Uz Sz close.
  have in_H0 : H0 (normal u).
    have sub : projected_in rho `<=` H0 by rewrite rel_H0=> v [].
    by move/closure_id: closed_H0 => ->; exact: (closureS sub).
  have : projected_in rho (normal u) by rewrite rel_H0; split=> //; exists u.
  by move=> [w [Bw Sw] equal]; exists w=> //; split=> //; exact: lt_trans Bw rho_r.
- move=> _ [u [Uu Su] <-].
  have [rho0 rho_r au] := radius_middle Uu.
  set rho := (mdist a u + r) / 2 in rho0 rho_r au *.
  have [_ discrete_rho _] := cut_conclusions rho0 rho_r.
  have [W [open_W Wu single]] := discrete_rho (normal u) (ex_intro2 _ _ u (conj au Su) erefl).
  exists (W `&` [set v : X | mdist (normal u) v < rho - mdist a u]); split.
  + exact: openI open_W (metric_open_ball_open _ _).
  + by split=> //; rewrite /= mdistxx; lra.
  + apply/seteqP; split.
      move=> v [[Wv close] [z [Uz Sz] zv]]; subst v.
      by rewrite -single; split=> //; exact: projected_local rho_r au Uz Sz close.
    move=> _ ->; split; first by split=> //; rewrite /= mdistxx; lra.
    by exists u.
- move=> x Ux.
  have [m [support_m density_x _]] := slice_point Ux (conj Ux (slice_self x)).
  exists m; split=> //.
    move=> z slice_z.
    have [m' [_ density_x' density_z]] := slice_point Ux slice_z.
    by rewrite -(partial_function_single_valued density_x' density_x).
  move=> A A_slice.
  pose d := mdist a x.
  have d_r : d < r := Ux.
  have d0 : 0 <= d := mdist_ge0 a x.
  pose rho (j : nat) := r - (r-d) / (j.+2)%:R.
  have gap j : 0 < (r-d) / (j.+2)%:R by rewrite divr_gt0 ?ltr0n ?subr_gt0.
  have gap_small j : (r-d) / (j.+2)%:R < r-d.
    by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?subr_gt0 // ltr1n.
  have rho_r j : rho j < r by rewrite /rho ltrBlDr ltrDl (gap j).
  have d_rho j : d < rho j by rewrite /rho ltrBrDr addrC -ltrBrDr (gap_small j).
  have rho0 j : 0 < rho j := le_lt_trans d0 (d_rho j).
  have rho_mono j j' : (j <= j')%N -> rho j <= rho j'.
    move=> jj; rewrite /rho lerD2l lerN2.
    rewrite ler_pdivrMr ?ltr0n // mulrAC ler_pdivlMr ?ltr0n // ler_pM2l ?subr_gt0 //.
    by rewrite ler_nat !ltnS.
  have cover y : U y -> exists j, B (rho j) y.
    move=> /= ay.
    have e0 : 0 < r - mdist a y by rewrite subr_gt0.
    pose N := Num.bound ((r-d) / (r - mdist a y)).
    have hN : (r-d) / (r - mdist a y) < N%:R.
      by apply: archi_boundP; rewrite divr_ge0 // subr_ge0 ltW.
    exists N; rewrite /= /rho ltrBrDr addrC -ltrBrDr.
    rewrite ltr_pdivrMr ?ltr0n //; rewrite ltr_pdivrMr // in hN.
    apply: (lt_le_trans hN); rewrite mulrC ler_pM2l // ler_nat.
    by apply/leqW/leqnSn.
  pose Aj j := A `&` B (rho j).
  have Aj_mono j j' : (j <= j')%N -> Aj j `<=` Aj j'.
    by move=> jj z [Az Bz]; split=> //; exact: lt_le_trans Bz (rho_mono j j' jj).
  have union : \bigcup_j Aj j = A.
    apply/seteqP; split; first by move=> z [j _ []].
    by move=> z Az; have [j Bz] := cover z (A_slice z Az).1; exists j.
  have mass_j j : mu (Aj j) = ((m%:R)%:E * H (Aj j))%E.
    have [_ _ masses] := cut_conclusions (rho0 j) (rho_r j).
    have [m' [_ density_m' mass_m']] := masses x (d_rho j).
    have := partial_function_single_valued
      (density_m' x (conj (d_rho j) (slice_self x))) density_x.
    move=> /eqP; rewrite eqe eqr_nat => /eqP <-.
    by apply: mass_m'=> z [Az Bz]; split=> //; exact: (A_slice z Az).2.
  have regular_V : is_regular_measure V.
    exact: borel_regular_is_regular measure_V (radon_borel_regular measure_V is_V.2).
  have limV : extended_increases_to (fun j => V [set w : L | Aj j (set_val w).1])
      (V [set w : L | A (set_val w).1]).
    have same : \bigcup_j [set w : L | Aj j (set_val w).1] =
        [set w : L | A (set_val w).1].
      rewrite -union; apply/seteqP; split=> w [j _ hj]; by exists j.
    have mono j j' : (j <= j')%N ->
        [set w : L | Aj j (set_val w).1] `<=` [set w : L | Aj j' (set_val w).1].
      by move=> jj w hw; exact: Aj_mono jj _ hw.
    rewrite -same; exact: (@regular_measure_continuity_below R L V measure_V regular_V
      (fun j => [set w : L | Aj j (set_val w).1]) mono).
  rewrite weightE; apply: (extended_order_limit_unique limV.2).
  have measure_H := @hausdorff_measure_is_measure R X k.
  case: (posnP m) => [m0 | m_pos].
    have zero : (fun j => V [set w : L | Aj j (set_val w).1]) = fun=> 0%E.
      by apply/funext=> j; rewrite -weightE mass_j m0 mul0e.
    by rewrite zero m0 mul0e; split=> [c c0 | c c0]; exists 0%N.
  have c0 : (0 < (m%:R : R)) by rewrite ltr0n.
  have measure_scaled := measure_scale_is_measure measure_H c0.
  have regular_scaled : is_regular_measure (measure_scale (m%:R) H).
    apply: borel_regular_is_regular measure_scaled _.
    exact: (@measure_scale_borel_regular R X H measure_H _ c0
      (@hausdorff_measure_borel_regular R X k)).
  have limH := regular_measure_continuity_below measure_scaled regular_scaled Aj_mono.
  rewrite union in limH.
  have equal : (fun j => V [set w : L | Aj j (set_val w).1]) =
      fun j => measure_scale (m%:R) H (Aj j).
    by apply/funext=> j; rewrite -weightE mass_j.
  by rewrite equal; exact: limH.2.
Qed.

End FlatLayerLocalVarifold.
