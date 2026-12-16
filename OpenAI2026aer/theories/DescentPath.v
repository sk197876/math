(** OpenAI (2026), Lemma 2.7. Apply the branch argument
    to the nearest distance of a support height. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import HausdorffMeasure MeasurePushforward MeasureSupport
  CoveringFamilyUP MetricClosedBalls InnerNormInequalities.
From OpenAI2026aer Require Import NormalList DescentScale DescentGeometry DescentBranch
  DescentLevel DescentCover DescentEnergy DescentPatch.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentPath.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation count := (@aer_density_count R n m U V p D).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.
Variables (qp : (0 < q)%N) (psi : inner_metric_space (@euclidean_inner_productP R m) -> X).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation B := (@metric_open_ball R Y).
Local Notation patch y r := (psi @` (B y r)).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation mh := (@hausdorff_measure_is_measure R X m).
Local Notation nu := (measure_pushforward p mu).
Local Notation supp := (U `&` measure_support mu).
Local Notation good := (aer_matching_fibre V p D g).
Local Notation wrong := [set x | count x <> (q%:R)%:E].
Local Notation dist u x := (aer_list_distance qp u (g x)).
Variables (v h M K C0 : R).
Local Notation width r e := (K*r*Num.sqrt e).
Variable tau : set X -> \bar R.
Variables (a : Y) (b s d t : R).
Local Notation cfg := (aer_patch_configuration V p D g qp psi v h M K C0).
Local Notation sel := (aer_patch_selection V p D g qp psi v h M K C0 tau a b s t).
Local Notation outer := (B a (4*s)).
Local Notation inner := (B a (s/2)).
Local Notation r := (aer_scale_radius b s).
Local Notation budget := (aer_scale_budget m b d).
Local Notation cross := (aer_energy_crossings psi tau nu a b s M).
Hypotheses (mt : is_measure tau) (mn : is_measure nu)
  (large : 40 <= b) (sp : 0 < s) (dn : 0 <= d) (tp : 0 < t)
  (total : (tau (psi @` outer) <= (d*s^+m)%:E)%E)
  (small : h*b^+m+h < v) (choose : sel).

Variables (x : X) (y : Y) (u : R).
Hypotheses (sx : supp x) (iy : inner y) (px : psi y = p x)
  (un : 0 <= u) (outside : t <= u \/ ~ cross u y).
Local Notation z := (aer_scale_centre a y).

(** Source for [aer_path_distance]: blueprint lt:config,
    eq:lt:increment-sup. Retain all distances realised by
    a list at the prescribed scale and energy level. *)
Definition aer_path_distance (i : nat) (w : R) :=
  exists (e : R) (l : listQ),
    [ /\ 0 <= e <= budget i, e <= u, cfg (z i) (r i) e l & w = dist l x ].

(** Source for [aer_path_local]: blueprint lt:config,
    all support points. *)
Lemma aer_path_local i w : aer_path_distance i w -> w <= C0*r i.
Proof.
move=> [e [l [_ _ data ->]]].
apply: (aer_patch_support data sx); exists y=> //.
exact (aer_branch_interior large sp iy i).
Qed.

(** Source for [aer_path_step]: blueprint lt:config,
    eq:lt:increment-two and eq:lt:increment-sup. The parent
    supplies both bounds for the next application of the
    selection. Compare the resulting lists on their overlap. *)
Lemma aer_path_step i w :
  aer_path_distance i w ->
  (t <= budget i.+1 /\ t <= u) \/
  exists w' f f', [ /\ aer_path_distance i.+1 w', 0 <= f <= budget i,
    0 <= f' <= budget i.+1, f <= u /\ f' <= u &
    w <= w' + K*(r i * Num.sqrt f + r i.+1 * Num.sqrt f') ].
Proof.
move=> [e [l [eb eu data ->]]]; have high := aer_patch_projected data.
case: (aer_child_energy mt mn large sp dn total iy un outside high)=> [stop|next].
- by left.
have [e' [eb' et eu' energy]] := next.
have inside : patch y (4*r i.+1) `<=` patch (z i) (r i).
  move=> w0 [c bc <-]; exists c=> //; exact (aer_branch_nesting large sp iy bc).
have sub : patch y (r i.+1) `<=` patch (z i) (r i).
  move=> w0 [c bc <-]; apply: inside; exists c=> //.
  apply: (lt_le_trans bc); apply: ler_peMl; last by rewrite ler1n.
  exact (ltW (andP (aer_radius_range large sp _)).1).
have mass := le_trans (measure_mono mn inside) high.
have few := aer_patch_wrong_count data inside.
have br := aer_radius_parent s large i.
rewrite -br in mass few.
have ba : B y (4*r i.+1) `<=` outer :=
  @aer_branch_enclosure R m b s a y large sp iy i.+1.
have rr := aer_radius_range large sp i.+1.
have le : 0 <= e' <= t by rewrite (andP eb').1 et.
have [l' cfg'] := @choose y _ _ rr ba le energy mass few.
have close := aer_patch_matching small (andP rr).1 br sub data cfg'.
have bd := aer_list_distance_match qp (g x) (aer_matches_sym close).
right; exists (dist l' x),e,e'; split=> //.
- by exists e',l'; split.
by rewrite mulrDr [K*(_*_)]mulrA [K*(r i.+1*_)]mulrA.
Qed.

(** Source for [aer_path_bound]: blueprint lt:config,
    eq:lt:config-sup and eq:lt:config-moment. Keep the
    configuration chosen on the first ball. *)
Theorem aer_path_bound (l : listQ) (beta : R) :
  (0 < m)%N -> 0 <= K -> 0 <= C0 -> 0 < beta -> beta < 1/2 ->
  m%:R*beta < 1 -> d <= u -> cfg a s d l ->
  dist l x <= aer_branch_constant (aer_scale_ratio m b beta) K (C0*b/Num.sqrt t) *
    (s * aer_level_height d u beta).
Proof.
move=> mp kn cn ep eh em du root.
have b1 : 1 < b by apply: (lt_le_trans _ large); rewrite ltr1n.
apply: (aer_descent_level mp b1 sp dn tp ep eh em kn cn aer_path_local aer_path_step).
exists d,l; rewrite /aer_scale_budget /aer_scale_radius /z /= !expr0 divr1 mul1r.
by split=> //; rewrite dn lexx.
Qed.
End DescentPath.
