(** OpenAI (2026), Proposition 7.4. Varifold mass on the part of a failed ball used in the inward test *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction.
From Federer Require Import LipschitzUP HausdorffMeasure HausdorffRestrictedLipschitz.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import TypicalPoints CompactSupportWeight.
From mathcomp Require Import lra ring.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import NearestTube TubeTilt ShapeTrace TiltBlock FailedBalls
  FailureCharge FailureTent.
From OpenAI2026aer Require Import InwardEntryMass InwardFibreDistance
  InwardFailedEntries InwardEntryWindow InwardFailedTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardEntrySelection.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).

Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Local Notation hA := (@euclidean_inner_productP R m).
Local Notation T := (R_n R m).
Local Notation Y := (inner_metric_space hA).
Local Notation NT := (inner_norm hA).
Local Notation HT := (@hausdorff_measure R Y m).
Local Notation p S := (@federer1959_nearest_point R n (closure S)).
Variables (H0 : G) (horizontal : X -> Y) (bad : set X) (j : nat) (a0 b0 c M : R).

Variables (S O : set X) (k : R) (tube : @aer_nearest_tube R n m S O k).
Local Notation foot := (fun x : X => horizontal (p S x)).
Local Notation pos0 := (fun z : GB => pt z).
Local Notation L0 := (@metric_subset R GB (pt @^-1` O)).
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation plane := (@aer_tangent_plane R n m S).
Local Notation HH := (aer_tube_manifold tube).
Local Notation near := (@aer_tube_range R n m S O k tube).
Local Notation entry := (@aer_inward_failed_entry R n m U V H0 horizontal bad a0).
Local Notation patch := (@aer_inward_failed_patch R n m U V H0 horizontal bad j a0 b0 c M).
Local Notation pairs := (@aer_inward_failed_pairs R n m U V H0 horizontal bad j a0 b0 c M).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E) (mp : 0 < M) (small : 0 < a0 <= 1)
  (proj : forall x y, NT (horizontal x-horizontal y) = N (set_val H0 (x-y)))
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (chart : forall x y, S x -> S y -> N (x-y) <= 2*NT (horizontal x-horizontal y))
  (slope : forall y, forall sy : S y, aer_tilt (aer_tangent_plane HH sy) H0 <= 1/32).


(** Source for [aer_inward_entry_set]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. We impose
    the three bounds directly on the ambient bundle. *)
Definition aer_inward_entry_set (w : Y) (ell : R) :=
  [set z : GB | [ /\ O (pt z), NT (foot (pt z)-w) <= a0*ell/4,
    b0*ell^+j <= N (pt z-p S (pt z)) & forall ox : O (pt z),
      aer_tilt (aer_tangent_plane HH (near ox)) z.2 <= 1/2 ] ].

(** Source for [aer_inward_entry_selection]: blueprint ce:weights,
    before eq:ce:payingweights. Use Lemma 7.2 on a smaller projected
    ball. Of the two separated entries take one at distance at least
    one twelfth of their separation from the comparison graph. *)
Lemma aer_inward_entry_selection (w : Y) (ell : R) :
  patch w ell ->
  (forall x, U x -> measure_support mu x -> bad x -> NT (horizontal x-w) <= a0*ell/8 ->
      O x /\ NT (foot x-w) <= a0*ell/4) ->
  ((c*ell^+m)%:E <= V (inc @^-1` aer_inward_entry_set w ell))%E.
Proof.
move=> [F [D [K [k0 [tube0 [B [ck ku near0 mass entries]]]]]]] window.
pose good := aer_inward_entry_set w ell.
pose f := fun x => horizontal (p F x).
have witness (s : Y) (bs : B s) : exists x Q,
    [ /\ K x, measure_support mu x, f x = s,
      partial_function_graph (tangent mu) x Q & good (x,Q) ].
  have [close [x [y [ex ey eq gap]]]] := entries _ bs.
  have inside z (ez : entry K tube0 s ell z) :
      O z /\ NT (foot z-w) <= a0*ell/4.
    have [kz sz bz hz [Q [dz [_ _ _ disp]]]] := ez.
    apply: (window z (ku _ kz) sz bz).
    have tri := inner_norm_triangle hA (horizontal z-horizontal (p F z)) (horizontal (p F z)-w).
    rewrite addrA subrK in tri.
    have le := le_trans (lip z (p F z)) disp.
    by rewrite -hz in close; lra.
  have one z (ez : entry K tube0 s ell z) (high : b0*ell^+j <= N (z-p S z)) :
      exists a Q, [ /\ K a, measure_support mu a, f a = s,
        partial_function_graph (tangent mu) a Q & good (a,Q) ].
    have [oz bound] := inside _ ez.
    have [kz sz _ hz [Q [dz [tq low tilt _]]]] := ez.
    exists z,Q; split=> //.
    split=> // ox.
    exact (aer_inward_tilt_transfer (@slope _ (near ox)) low tilt).
  have [kx sx _ hx [A [dx [tx ax _ _]]]] := ex.
  have [ky sy _ hy [B0 [dy _]]] := ey.
  have horizontal_gap := @aer_inward_fibre_projection R n m H0 horizontal proj
    F D k0 tube0 x y dx dy eq ax.
  have large := @aer_inward_fibre_distance R n m horizontal S O k tube chart lip x y
    (inside _ ex).1 (inside _ ey).1 horizontal_gap.
  have low : b0*ell^+j <= N (x-y)/12.
    by rewrite ler_pdivlMr // mulrC mulrA.
  case: large=> high.
    exact (one x ex (le_trans low high)).
  exact (one y ey (le_trans low high)).
have upper := @aer_inward_entry_mass R n m U V mn ou integral K good ck ku
  Y f M stationary near0 B witness.
exact (@aer_inward_cancel_lipschitz R m c M ell _ mp (le_trans mass upper)).
Qed.

Variables (failures : set (Y * R)) (C : R).
Hypotheses (cp : 0 < C) (j2 : (2 <= j)%N) (pair : pairs failures)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (room : exists r, 0 < r /\ forall x,
    U x -> measure_support mu x -> bad x -> NT (horizontal x) < r -> O x)
  (height : forall x, O x -> measure_support mu x ->
    N (x-p S x) <= C*(aer_tent failures (horizontal x))^+j).

(** Source for [aer_inward_graph_tests]: blueprint ce:weights,
    before eq:ce:payingweights. The selected positions lie in
    the smaller tube. Restricting the varifold to this open set
    therefore preserves the lower bound. *)
Theorem aer_inward_graph_tests :
  @aer_inward_graph_separation R n m k S O tube V0 horizontal failures a0 b0 c j.
Proof.
have [d [dp pick]] := @aer_inward_entry_window R n m U V horizontal failures j a0 C
  S O bad j2 small cp lip bound room height.
exists d; split=> // x y ell ox low fy close deep size w centre.
have [ep select] := @pair _ _ fy.
have gap : NT (y-w) < 30*ell.
  have tri := inner_norm_triangle hA (y-foot x) (foot x-w).
  rewrite addrA subrK in tri.
  have step := ler_piMl (ltW ep) (andP small).2.
  by lra.
have window := pick (foot x) w ell low (introT andP (conj ep size)) deep centre.
have bound0 := aer_inward_entry_selection (select _ gap) window.
pose good := aer_inward_entry_set w ell.
exists (set_val @^-1` good : set L0); split.
- change ((c*ell^+m)%:E <= allard_local_to_ambient V0 good)%E.
  rewrite allard_local_open_restrict_ambient.
  have eq : good `&` pt @^-1` O = good.
    by apply/seteqP; split=> z; [move=> [gz _] | move=> gz; split=> //; case: gz].
  by rewrite eq.
move=> z [_ a b tilt]; split=> //.
exact (tilt (set_valP z)).
Qed.
End InwardEntrySelection.
