(** Federer (1969), 4.5.4, p. 477. Sets of finite Lebesgue volume
    whose upper density exceeds t at every point admit a countable
    ball cover with the displayed perimeter bound on radii. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormOpenDomainLaws EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanMetricSeparability EuclideanOpenFivefoldCover
  DisjointBallCentersCountable MetricClosedBalls MetricDensities
  EuclideanClosedBallVolume MeasureUP MeasureBasic MeasureRestriction
  NonnegativeSum RealPower RealPowerNaturalHausdorff
  EuclideanCharacteristicCurrent CurrentBoundary CurrentMassSealed
  CurrentFiniteMassRepresentation SubgraphCoreRelativeIsoperimetric
  SubgraphCorePerimeterFivefold GaussGreenBallFractions.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCorePerimeterCover.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation n := k.+2.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R (R_n R n) NX x).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation Char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation alpha := (@euclidean_unit_ball_volume R n).

(** Source for [subgraph_core_perimeter_level_cover]: retain the
    original radii at which the fraction equals t, in the fivefold
    covering argument of Federer 4.5.4, p. 477, as used on p. 492. *)
Theorem subgraph_core_perimeter_level_cover (P : set X)
    (hP : measure_measurable L P) t :
  (L P < +oo)%E -> 0 < t -> t < 1 / 2 ->
  (forall x, P x ->
    (t%:E < upper_metric_density n (measure_restrict L P) x)%E) ->
  exists (S : set X) (r : X -> R), countable S /\ S `<=` P /\
    (forall x, S x -> 0 < r x /\
      L (P `&` metric_closed_ball x (r x)) = (t * (alpha * (r x)^+n))%:E) /\
    P `<=` \bigcup_(x in S) metric_closed_ball x (5 * r x) /\
    (nonnegative_sum S (fun x => ((5 * r x)^+m)%R%:E) <=
     (@subgraph_core_perimeter_fivefold_constant R k t)%:E *
       @CurrentMass.value R h2 n m Full hFull (bd (Char P hP)))%E.
Proof.
move=> hFinite ht htHalf hUpper.
have hn : (0 < n)%N by [].
have [Rmax [_ hCross]] := @gauss_green_ball_fraction_level_radii R n hn P t
  hP hFinite ht hUpper.
have hChoose x : exists r : R, P x ->
    0 < r /\ r <= Rmax /\
    L (P `&` metric_closed_ball x r) = (t * (alpha * r^+n))%:E.
  case: (pselect (P x))=> hx.
  - have [r hr] := hCross x hx.
    by exists r=> _.
  by exists 0=> h; exfalso; exact: hx h.
have [r hr] := choice hChoose.
have hPos x : P x -> 0 < r x := fun hx => (hr x hx).1.
have hMax : exists c : R, forall x, P x -> r x <= c.
  by exists Rmax=> x hx; exact: (hr x hx).2.1.
have hFrac x : P x ->
    L (P `&` metric_closed_ball x (r x)) = (t * (alpha * (r x)^+n))%:E :=
  fun hx => (hr x hx).2.2.
pose M := @CurrentMass.value R h2 n m Full hFull (bd (Char P hP)).
case: (ltP M (+oo%E)) => hM.
- have hB := @current_finite_mass_representation R h2 n m Full hFull
    (bd (Char P hP)) hM.
  have [S [hCount [hSP [hCover hSum]]]] :=
    @subgraph_core_perimeter_fivefold_cover R h2 k P hP hB t ht htHalf r
      hPos hMax hFrac.
  exists S, r; split=> //; split=> //; split; last by split.
  by move=> x hx; split; [exact: hPos x (hSP x hx)|exact: hFrac x (hSP x hx)].
have eM : M = +oo%E by apply / eqP; rewrite eq_le leey hM.
have [S [hSP [hDis hCover]]] :=
  @euclidean_positive_radius_open_fivefold_cover R m P r hPos hMax.
have hSPos x : S x -> 0 < r x := fun hx => hPos x (hSP x hx).
have hCount := @separable_disjoint_ball_centers_countable R X S r
  (@euclidean_metric_separable R n) hSPos hDis.
exists S, r; split=> //; split=> //; split.
- by move=> x hx; split; [exact: hSPos x hx|exact: hFrac x (hSP x hx)].
split.
- move=> x hx; have [y hy hz] := hCover x hx.
  by exists y=> //; exact: ltW hz.
have hC := @subgraph_core_perimeter_fivefold_constant_positive R k t ht.
fold M.
by rewrite eM gt0_muley ?lte_fin ?leey.
Qed.

(** Source for [federer_4_5_4]: the countable positive-radius
    ball cover and the sum of radii to degree n-1 in the first
    display of Federer 4.5.4, p. 477. *)
Theorem federer_4_5_4 (P : set X) (hP : measure_measurable L P) t :
  (L P < +oo)%E -> 0 < t -> t < 1 / 2 ->
  (forall x, P x ->
    (t%:E < upper_metric_density n (measure_restrict L P) x)%E) ->
  exists (S : set X) (rho : X -> R), countable S /\ S `<=` P /\
    (forall x, S x -> 0 < rho x) /\
    P `<=` \bigcup_(x in S) metric_closed_ball x (rho x) /\
    (nonnegative_sum S (fun x => ((rho x)^+m)%R%:E) <=
     (@subgraph_core_perimeter_fivefold_constant R k t)%:E *
       @CurrentMass.value R h2 n m Full hFull (bd (Char P hP)))%E.
Proof.
move=> hFinite ht htHalf hUpper.
have [S [r [hCount [hSP [hLevel [hCover hSum]]]]]] :=
  @subgraph_core_perimeter_level_cover P hP t hFinite ht htHalf hUpper.
exists S, (fun x => 5 * r x); split=> //; split=> //; split; last by split.
by move=> x hx; rewrite mulr_gt0 ?ltr0n //; exact: (hLevel x hx).1.
Qed.

(** Source for [subgraph_core_perimeter_level_radius_bound]: the
    crossing-radii bound associated with Federer 4.5.4, p. 477,
    for P contained in a ball. The fivefold enlargement retains
    a radius bounded by a fixed multiple of the containing radius,
    as needed in the cylinder estimate on p. 493. *)
Lemma subgraph_core_perimeter_level_radius_bound (P : set X) (a x : X) s r t :
  0 < s -> 0 < r -> 0 < t -> P `<=` metric_closed_ball a s ->
  L (P `&` metric_closed_ball x r) = (t * (alpha * r^+n))%:E ->
  5 * r <= 5 * (real_power (t^-1) ((n%:R)^-1) * s).
Proof.
move=> hs hr ht hPS hFrac.
have hSub : P `&` metric_closed_ball x r `<=` metric_closed_ball a s.
  by move=> y [hy _]; exact: hPS y hy.
have h := @measure_mono R X L (euclidean_lebesgue_is_measure R n) _ _ hSub.
have hAlpha := (euclidean_unit_ball_volumeE R n).2.
rewrite hFrac (@euclidean_closed_ball_normalized_volume R n a s (ltW hs))
  lee_fin (mulrCA t alpha) (ler_pM2l hAlpha) in h.
pose q := real_power (t^-1) ((n%:R)^-1).
have htInv : 0 < t^-1 by rewrite invr_gt0.
have hq : 0 < q := @real_power_strictly_positive R (t^-1) ((n%:R)^-1) htInv.
have hN : (0 < n%:R :> R) by rewrite ltr0n.
have hNinv : (0 < (n%:R)^-1 :> R) by rewrite invr_gt0.
have eQ : q^+n = t^-1.
  rewrite -(@real_power_natural_exponent R q n (ltW hq)).
  have hRoot := @real_power_root_cancel R (t^-1) ((n%:R)^-1) (ltW htInv)
    hNinv.
  by rewrite invrK in hRoot.
have hPow : r^+n <= (q * s)^+n.
  rewrite exprMn eQ.
  have hInv := @ler_wpM2l R (t^-1) (ltW htInv) _ _ h.
  have ht0 : t != 0 by rewrite (gt_eqF ht).
  by rewrite mulrA (mulVf ht0) mul1r in hInv.
have hR : r <= q * s.
  have hn : (0 < n)%N by [].
  have e := @ler_pXn2r R n hn r (q * s) (ltW hr)
    (mulr_ge0 (ltW hq) (ltW hs)).
  by rewrite -e.
have hFive : 0 <= (5:R) by rewrite ler0n.
exact: (@ler_wpM2l R 5 hFive _ _ hR).
Qed.

End SubgraphCorePerimeterCover.
