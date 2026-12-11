(** Giusti (2003), section 10.3, the regular-boundary argument.
    Use the estimates at the sphere to start the interior
    iteration, and use the total quadratic moment at large radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities Hom EuclideanLebesgueDimensions MeasureUP
  MeasureFiniteClosure MeasureRestriction FiniteBorelProductRestriction RestrictedFunctionMeasurability MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP CoveringFamilyUP MetricClosedBalls ClassOneWeakHarmonic.
From Giusti2003 Require Import BoundaryHessianCentredComparison InteriorHessianMomentRestriction.
From Giusti2003 Require Import BoundaryBallInteriorRadius.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryBallCampanatoGluing.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation OB := (@metric_open_ball R E).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ball := (OB (0:E) r).
Local Notation cap x s := (ball `&` OB x s).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : E -> HT))).
Local Notation full G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation shift G L := (fun i x => G i x-L i).

Theorem giusti_10_13_ball_campanato_gluing (delta Cb Ci : R) :
  0 < delta -> 0 <= Cb -> 0 <= Ci ->
  exists K, 0 <= K /\ forall (G : 'I_m -> E -> H) E0 b,
    0 <= E0 -> (forall i, M ball (G i)) -> I ball (full G) b -> b <= E0 ->
    (forall p s, NX p=r -> 0 < s -> s <= delta ->
      exists L q, I (cap p s) (full (shift G L)) q /\ q <= Cb*E0*s^+m) ->
    (forall (z : E) outer B, 0 < outer -> OB z outer `<=` ball -> 0 <= B ->
      (exists L q, I (OB z outer) (full (shift G L)) q /\ q <= B*outer^+m) ->
      forall t, 0 < t -> t <= outer ->
        exists L q, I (OB z t) (full (shift G L)) q /\ q <= Ci*(B+E0)*t^+m) ->
    forall z s, metric_closed_ball (0:E) r z -> 0 < s ->
      exists L q, I (cap z s) (full (shift G L)) q /\ q <= K*E0*s^+m.
Proof.
move=> hDelta hCb hCi.
pose rho := delta/8.
pose S0 := (rho^+m)^-1.
pose S1 := Cb*(3:R)^+m.
pose S := S0+S1.
pose K := S+Ci*(S+1).
have hrho : 0 < rho by rewrite /rho divr_gt0 ?ltr0n.
have hpow : 0 < rho^+m := exprn_gt0 _ hrho.
have hS0 : 0 <= S0 by rewrite /S0 invr_ge0 ltW.
have hS1 : 0 <= S1 := mulr_ge0 hCb (exprn_ge0 _ (ler0n R 3)).
have hS : 0 <= S := addr_ge0 hS0 hS1.
have hCiS := mulr_ge0 hCi (addr_ge0 hS ler01).
exists K; split; first exact (addr_ge0 hS hCiS).
move=> G E0 b hE0 hG hI hb hBoundary hInterior z s hz hs.
have hCapMeas x t : measure_measurable Leb (cap x t) := @measure_measurable_intersection R E Leb hLeb _ _
  (@elliptic_open_ball_measurable R m (0:E) r) (@elliptic_open_ball_measurable R m x t).
have hRestr (U V : set E) (hUB : U `<=` ball) (hVU : V `<=` U) (hVM : measure_measurable Leb V)
    (L : 'I_m -> H) q : I U (full (shift G L)) q -> exists q0, I V (full (shift G L)) q0 /\ q0 <= q.
  move=> hQ.
  have hUM i : M U (G i).
    rewrite -(@Federer.FiniteBorelProductRestriction.measure_restrict_nested_subset R E Leb ball U hUB).
    exact: (@Federer.RestrictedFunctionMeasurability.measurable_function_for_restricted_measure
      R E HT (mu ball) (hm ball) U _ (hG i)).
  have hU1 i := @giusti_10_39_shifted_column_measurable R E m k (mu U) (hm U) (G i) (L i) (hUM i).
  have [d [_ [hd hD]]] := @giusti_10_38_hessian_moment_restrict R E m k Leb hLeb U V hVU hVM
    (shift G L) q hU1 hQ.
  by exists (\sum_i d i).
pose L0 := (fun _ : 'I_m => (0:H)).
have hI0 : I ball (full (shift G L0)) b.
  have e : full (shift G L0)=full G.
    apply: funext=> x; by apply: eq_bigr=> i _; rewrite subr0.
  by rewrite e.
have hSglobal t (hT : rho <= t) : E0 <= S*E0*t^+m.
  have hT0 := lt_le_trans hrho hT.
  have h : E0 <= S0*E0*t^+m.
    have hpowN : rho^+m != 0 by rewrite gt_eqF.
    have he : S0*E0*rho^+m = E0 by rewrite /S0 mulrAC (mulVf hpowN) mul1r.
    rewrite -{1}he.
    apply: (@ler_wpM2l R _ (mulr_ge0 hS0 hE0)).
    have hMon := lerXn2r m (ltW hrho) (ltW hT0) hT.
    exact hMon.
  apply: le_trans h _.
  apply: (@ler_wpM2r R _ (exprn_ge0 _ (ltW hT0)) _ _).
  by apply: (@ler_wpM2r R _ hE0 _ _); rewrite /S lerDl.
have hSfinal t (ht : 0 < t) : S*E0*t^+m <= K*E0*t^+m.
  apply: (@ler_wpM2r R _ (exprn_ge0 _ (ltW ht)) _ _).
  by apply: (@ler_wpM2r R _ hE0 _ _); rewrite /K lerDl.
case: (ltP s rho)=> [hsr|hsr].
- have [p [hp hDist]] := @giusti_10_13_radial_sphere_distance R n r hr z hz.
  pose d := r-NX z.
  have hD : 0 <= d by rewrite /d -hDist; exact: inner_norm_nonnegative.
  have h3 t (ht : t <= rho) : 3*t <= delta.
    have h := @ler_wpM2l R 3 (ler0n R 3) _ _ ht.
    apply: le_trans h _.
    have he : 3*rho=delta*(3/8) by rewrite /rho; ring.
    rewrite he -{2}(mulr1 delta) (ler_pM2l hDelta) (ler_pdivrMr _ _ (ltr0n R 8)) mul1r.
    lra.
  have hSeed t (ht : 0 < t) (htR : t <= rho) (hd : d <= 2*t) :
      exists L q, I (cap z t) (full (shift G L)) q /\ q <= S*E0*t^+m.
    have hDt : NX (z-p) <= 2*t by rewrite hDist.
    have hSub0 := @giusti_10_13_ball_enlarge_to_sphere R n z p t (2*t) hDt.
    have e : t+2*t = 3*t by ring.
    rewrite e in hSub0.
    have hSub : cap z t `<=` cap p (3*t) by move=> x [hx hY]; split=> //; exact: hSub0 x hY.
    have [L [q [hq hQ]]] := @hBoundary p (3*t) hp (mulr_gt0 (ltr0n R 3) ht) (h3 t htR).
    have [q0 [hq0 hQ0]] := @hRestr (cap p (3*t)) (cap z t) (fun x hx => hx.1) hSub (hCapMeas z t) L q hq.
    exists L,q0; split; first exact hq0.
    apply: le_trans hQ0 (le_trans hQ _).
    rewrite exprMn [Cb*E0*(3^+m*t^+m)](_ : Cb*E0*(3^+m*t^+m)=S1*E0*t^+m); last by rewrite /S1; ring.
    apply: (@ler_wpM2r R _ (exprn_ge0 _ (ltW ht)) _ _).
    by apply: (@ler_wpM2r R _ hE0 _ _); rewrite /S lerDr.
  case: (leP d (2*s))=> [hd|hd].
  + have [L [q [hq hQ]]] := @hSeed s hs (ltW hsr) hd.
    exists L,q; exact (conj hq (le_trans hQ (hSfinal s hs))).
  pose outer := Order.min (d/2) rho.
  have hsOut : s < outer.
    rewrite /outer lt_min hsr andbT (ltr_pdivlMr _ _ (ltr0n R 2)).
    by rewrite mulrC.
  have hOut : 0 < outer := lt_trans hs hsOut.
  have hOutD : outer <= d.
    have hHalf : d/2 <= d by lra.
    have hOutHalf : outer <= d/2 by rewrite /outer ge_min lexx.
    exact: le_trans hOutHalf hHalf.
  have hBallOut := @giusti_10_13_interior_ball_inside R n r z outer hOutD.
  have hBallS := subset_trans (fun x hx => lt_le_trans hx (ltW hsOut)) hBallOut.
  have eCap t (hB : OB z t `<=` ball) : cap z t=OB z t.
    apply/seteqP; split=> x; first by case.
    by move=> hx; split; [exact: hB x hx|exact: hx].
  have hBase : exists L q, I (OB z outer) (full (shift G L)) q /\ q <= S*E0*outer^+m.
    case: (leP (d/2) rho)=> hScale.
    * have eOut : outer=d/2 by rewrite /outer (min_idPl hScale).
      have hD0 : d <= 2*outer by rewrite eOut [2*_]mulrC divfK ?pnatr_eq0.
      have [L [q [hq hQ]]] := @hSeed outer hOut ltac:(by rewrite eOut) hD0.
      exists L,q; split; last exact hQ.
      by rewrite (@eCap outer hBallOut) in hq.
    have eo : outer=rho by rewrite /outer (min_idPr (ltW hScale)).
    have [q [hq hQ]] := @hRestr ball (OB z outer) (fun x hx => hx) hBallOut
      (@elliptic_open_ball_measurable R m z outer) L0 b hI0.
    exists L0,q; split; first exact hq.
    exact: le_trans hQ (le_trans hb (hSglobal outer ltac:(by rewrite eo))).
  have [L [q [hq hQ]]] := @hInterior z outer (S*E0) hOut hBallOut (mulr_ge0 hS hE0) hBase s hs (ltW hsOut).
  exists L,q; split; first by rewrite (@eCap s hBallS).
  apply: le_trans hQ _.
  have e : Ci*(S*E0+E0) = Ci*(S+1)*E0 by ring.
  rewrite e.
  apply: (@ler_wpM2r R _ (exprn_ge0 _ (ltW hs)) _ _).
  by apply: (@ler_wpM2r R _ hE0 _ _); rewrite /K lerDr.
have [q [hq hQ]] := @hRestr ball (cap z s) (fun x hx => hx) (fun x hx => hx.1)
  (hCapMeas z s) L0 b hI0.
exists L0,q; split; first exact hq.
exact: le_trans hQ (le_trans hb (le_trans (hSglobal s hsr) (hSfinal s hs))).
Qed.
End BoundaryBallCampanatoGluing.
