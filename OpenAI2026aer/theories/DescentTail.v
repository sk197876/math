(** OpenAI (2026), Lemma 2.7. The support bound and
    the distribution of distances for the same configuration. *)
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

From Federer Require Import RealPower HausdorffMeasure MeasurePushforward MeasureSupport
  CoveringFamilyUP MetricClosedBalls InnerNormInequalities.
From OpenAI2026aer Require Import NormalList DescentScale DescentGeometry DescentBranch
  DescentLevel DescentCover DescentEnergy DescentPatch DescentPath.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentTail.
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
Hypotheses (mw : is_measure mu) (mp : (0 < m)%N) (mn0 : 0 <= M)
  (kn : 0 <= K) (cn : 0 <= C0) (dt : d <= t).
Variable l : listQ.
Hypothesis root : cfg a s d l.
Variable beta : R.
Hypotheses (ep : 0 < beta) (eh : beta < 1/2) (em : m%:R*beta < 1).
Local Notation H := (aer_branch_constant (aer_scale_ratio m b beta) K (C0*b/Num.sqrt t)).
Local Notation I := (supp `&` (p @^-1` (psi @` inner))).
Local Notation pow := (@real_power R).

(** Source for [aer_descent_sup]: blueprint eq:lt:config-sup.
    Use the stopping threshold as energy level. *)
Theorem aer_descent_sup x :
  I x -> dist l x <= (H * pow t (1/2-beta))*s*pow d beta.
Proof.
move=> [sx [y iy px]].
have bound := aer_path_bound mt mn large sp dn tp total small choose
  sx iy px (ltW tp) (or_introl (lexx t)) mp kn cn ep eh em dt root.
by rewrite /aer_level_height [H * _]mulrA [H*s * _]mulrA
    [H*s*_*_]mulrAC [H*s*_]mulrAC in bound.
Qed.

(** Source for [aer_descent_inner_mass]: blueprint lt:config,
    eq:lt:increment-two. Use only the first projected mass bound. *)
Lemma aer_descent_inner_mass : (mu I <= (M*s^+m)%:E)%E.
Proof.
apply: (le_trans _ (aer_patch_projected root)).
apply: (measure_mono mw)=> x [_ [y iy eq]]; exists y=> //.
have hs : s/2 < s by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
exact (lt_trans iy hs).
Qed.

Hypotheses (inj : forall x y, outer x -> outer y -> psi x = psi y -> x = y)
  (meas : forall y r, B y r `<=` outer -> measure_measurable tau (patch y r)).

(** Source for [aer_descent_tail]: blueprint eq:lt:config-moment.
    For every energy level u at least d the mass of heights
    exceeding the corresponding bound is at most a constant
    times d/u times the volume scale. *)
Theorem aer_descent_tail u :
  0 < u -> d <= u ->
  (mu (I `&` [set x | (H*(s*aer_level_height d u beta) < dist l x)%R]) <=
    (M*b^+m * (d/u)*s^+m)%:E)%E.
Proof.
move=> up du.
have bound := aer_crossings_bound mt mn large total inj meas mn0 up.
apply: (le_trans _ bound).
apply: (measure_mono mw)=> x [[sx [y iy px]] high].
exists y=> //; apply: contrapT=> out.
have low := aer_path_bound mt mn large sp dn tp total small choose
  sx iy px (ltW up) (or_intror out) mp kn cn ep eh em du root.
by move: high; rewrite /= ltNge low.
Qed.
End DescentTail.
