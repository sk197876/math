(** OpenAI (2026), Lemma 2.7. Data retained for each
    continuing ball in the descent. *)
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
From OpenAI2026aer Require Import NormalList DescentScale DescentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentPatch.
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
Local Notation d := (@upper_metric_density R X m mu).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation fibre y := ([set x | p x = y] `&` W).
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

(** Source for [aer_patch_configuration]: blueprint lt:config,
    eq:lt:increment-two and eq:lt:increment-sup. The volume
    and exceptional set bounds have the same unit r^m. *)
Record aer_patch_configuration (y : Y) (r e : R) (u : listQ) : Prop := {
  aer_patch_volume : ((v*r^+m)%:E <= Ha (patch y r))%E;
  aer_patch_projected : (nu (patch y r) <= (M*r^+m)%:E)%E;
  aer_patch_exceptions :
    (Ha ((patch y r) `&` ~` (good u (width r e))) <= (h*r^+m)%:E)%E;
  aer_patch_support : forall x, supp x -> (patch y (r/2)) (p x) -> dist u x <= C0*r
}.

(** Source for [aer_patch_wrong_count]: blueprint lt:config,
    propagation of the selected integer. A fibre matching
    the configuration has the prescribed count. *)
Lemma aer_patch_wrong_count y r e u (A : set X) :
  aer_patch_configuration y r e u -> A `<=` patch y r ->
  (Ha (A `&` wrong) <= (h*r^+m)%:E)%E.
Proof.
move=> cfg sub; apply: (le_trans _ (aer_patch_exceptions cfg)).
apply: (measure_mono mh)=> x [ax ne]; split; first exact (sub _ ax).
by move=> [eq _]; exact (ne eq).
Qed.

(** Source for [aer_patch_matching]: blueprint lt:config,
    eq:lt:increment-two. At a continuing child choose a good
    fibre shared with the parent. *)
Lemma aer_patch_matching (a y : Y) (r t e f b : R) (u u' : listQ) :
  (h*b^+m+h < v) -> 0 < t -> b*t = r ->
  patch y t `<=` patch a r ->
  aer_patch_configuration a r e u -> aer_patch_configuration y t f u' ->
  aer_matches u u' (width r e + width t f).
Proof.
move=> small tp br sub first second; apply: contrapT=> no.
have cover : patch y t `<=` ((patch a r) `&` ~` (good u (width r e))) `|`
    ((patch y t) `&` ~` (good u' (width t f))).
  move=> x hx; case: (pselect (good u (width r e) x))=> gx.
  - right; split=> // other; apply: no.
    have [_ [l [el close]]] := gx.
    exact (aer_matches_comp (aer_matches_sym close) (aer_matching_enumeration other el)).
  by left; split; first exact (sub _ hx).
have hi := le_trans (aer_patch_volume second) (le_trans (measure_binary_cover mh cover)
  (leeD (aer_patch_exceptions first) (aer_patch_exceptions second))).
rewrite -EFinD lee_fin -br exprMn mulrA -mulrDl ler_pM2r ?exprn_gt0 // in hi.
by move: small; rewrite ltNge hi.
Qed.
(** Source for [aer_patch_selection]: blueprint lt:config,
    descent after eq:lt:config-sup. The parent supplies a
    mass bound and an exceptional volume for the count on
    the enlarged child. The latter identifies the integer
    selected there by Lemma 2.5. *)
Definition aer_patch_selection (tau : set X -> \bar R) (a : Y) (b s t : R) :=
  forall (y : Y) (r e : R), 0 < r <= s -> B y (4*r) `<=` B a (4*s) ->
    0 <= e <= t ->
    (tau (patch y (4*r)) <= (e*r^+m)%:E)%E ->
    (nu (patch y (4*r)) <= (M*(b*r)^+m)%:E)%E ->
    (Ha ((patch y (4*r)) `&` wrong) <= (h*(b*r)^+m)%:E)%E ->
    exists u, aer_patch_configuration y r e u.
End DescentPatch.
