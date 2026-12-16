(** Menne (2010), proof of Lemma 3.7, p. 383.
    Allard 6.4 gives a subsequential limit of the stationary
    integral varifolds with bounded mass in the unit ball.
    Stationarity and concentration on the prescribed tangent
    plane persist in the weak limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MetricSubsetBackground MetricSubsetSeparability EuclideanBallVolume
  MeasureUP MeasureBasic MeasurePushforward CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardLocalVarifoldSimilarity AllardLocalLimitStationary AllardRadonMeasures
  AllardWeakTopology AllardWeakConvergence AllardCompactnessStatement AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerLocalCompactness.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1 + l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation U := (@metric_open_ball R X (0:X) 1).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation variation := (@allard_local_total_first_variation R m k.+1 U).
Local Notation weight := (@local_varifold_weight R m k.+1 U).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Variable T : projection_grassmann R m k.+1.
Local Notation Q := [set z : L | (inc z).2 <> T].
Local Notation KC := (@compactly_supported_continuous_functions R L).

Definition menne_3_7_stationary_local_family M : set (allard_weak_space R L) :=
  [set V | is_local_integral_varifold V /\ variation V U = 0%E /\ V Q = 0%E /\
    (V setT <= (M*omega)%:E)%E].

Theorem menne_3_7_stationary_local_subsequence M (V_ : nat -> allard_weak_space R L) :
  @allard_6_4_statement R m k.+1 ->
  0 <= M -> (forall j, menne_3_7_stationary_local_family M (V_ j)) ->
  exists (phi : nat -> nat) (V : allard_weak_space R L),
    (forall j, (phi j < phi j.+1)%N) /\ menne_3_7_stationary_local_family M V /\
    (fun j => V_ (phi j)) @ \oo --> V /\
    forall f, KC f -> (fun j => radon_value (V_ (phi j)) f) @ \oo --> radon_value V f.
Proof.
move=> compactness M0 members.
have open_U := @metric_open_ball_open R X 0 1.
have total W : weight W U = W setT.
  rewrite /local_varifold_weight varifold_weightE /allard_local_to_ambient /measure_pushforward.
  congr (W _); apply/seteqP; split=> // z _; exact: set_valP z.
have cover : U = \bigcup_(j : nat) U.
  by apply/seteqP; split=> x; [move=> Ux; exists 0%N | move=> [j _ Ux]].
have bound0 : 0 <= M*omega := mulr_ge0 M0 (ltW (euclidean_unit_ball_volumeE R k.+1).2).
have in_compact j : @allard_6_4_set R m k.+1 U (fun _ => U) (fun _ => M*omega) (V_ j).
  have [integral [stationary [_ mass]]] := members j.
  by split=> // a; rewrite total stationary adde0.
have [phi [V [increasing in_family weak tests]]] := @allard_6_4_sequential R m k.+1
  compactness U (fun _ => U) (fun _ => M*omega)
  open_U (fun _ => open_U) (fun _ => @subset_refl X U) cover (fun _ => bound0) V_ in_compact.
have is_V : allard_local_varifold V := in_family.1.1.
have is_V_ j : allard_local_varifold (V_ (phi j)) := (members (phi j)).1.1.
have stationary : variation V U = 0%E.
  apply: (@allard_local_limit_stationary R m k.+1 U (fun j => V_ (phi j)) V (fun _ => 0)
    is_V_ is_V tests (cvg_cst _))=> j.
  by rewrite (members (phi j)).2.1.
have plane_cont : continuous (fun z : L => (inc z).2).
  by move=> z; exact: continuous_comp (@metric_subset_inclusion_continuous R GB (pi @^-1` U) z)
    (@grassmann_bundle_plane_continuous R m k.+1 (inc z)).
have open_Q : open Q.
  change (open ((fun z : L => (inc z).2) @^-1` (~` [set T]))).
  apply: ((continuousP _).1 plane_cont _).
  apply: closed_openC; apply: accessible_closed_set1.
  apply: hausdorff_accessible; exact: metric_hausdorff.
have radon (W : set L -> \bar R) : allard_local_varifold W -> is_allard_radon_measure W.
  by move=> [measure regular]; exact: allard_2_6_2_federer_to_allard measure regular.
have [D [countable_D dense_D]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R m k.+1).
have [lower _] := (@allard_2_6_2_c R L D countable_D dense_D (@allard_local_bundle_locally_compact R m k.+1 U open_U)
  (fun j => V_ (phi j)) V (fun j => radon _ (is_V_ j)) (radon _ is_V)).1 weak.
have lower_Q := lower Q open_Q.
have zero_plane : (fun j => V_ (phi j) Q) = (fun _ => 0%E).
  by apply: funext=> j; exact: (members (phi j)).2.2.1.
rewrite zero_plane (cvg_limn_einf_sup (cvg_cst _)).1 in lower_Q.
have plane : V Q = 0%E.
  apply/eqP; rewrite eq_le lower_Q; exact: measure_nonnegative is_V.1 _.
have mass : (V setT <= (M*omega)%:E)%E.
  by move: (in_family.2 0%N); rewrite total stationary adde0.
exists phi, V; split; first exact: increasing.
split; first exact (conj in_family.1 (conj stationary (conj plane mass))).
by split.
Qed.

End StationaryLayerLocalCompactness.
