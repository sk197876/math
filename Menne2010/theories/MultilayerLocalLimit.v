(** Menne (2010), proofs of Lemmas 3.6 and 3.11, pp. 382 and 385.
    The limiting varifold is integral on the limiting open set.
    On each relatively compact open restriction the local bound
    holds on a tail, so Allard 6.4 applies there. Its integral
    compact cuts then assemble over the open exhaustion. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions cardinality reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MeasureUP MeasureBasic MeasurePushforward MeasureRestriction CompactFiniteCover
  MeasureAlmostBasic CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardWeakTopology AllardLocalVarifolds AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardLocalVarifoldOpenRestriction AllardCompactnessStatement AllardCompactnessTheorem
  AllardLocalIntegralCut AllardLocalIntegralAssembly AllardAmbientOpenRestriction.
From Menne2010 Require Import WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerLocalLimit.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation restriction U := (@allard_ambient_open_restrict R n k.+1 U).
Local Notation weight U := (@local_varifold_weight R n k.+1 U).
Local Notation variation U := (@allard_local_total_first_variation R n k.+1 U).
Variables (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) (M C : R).
Hypotheses (dimension : (k.+1 <= n)%N) (M0 : 0 <= M) (C0 : 0 <= C)
  (integral : forall j, is_integral_varifold (V_ j))
  (is_V : is_varifold V) (converges : forall f : GB -> R, compactly_supported_continuous_functions f ->
    (fun j => (radon_value (V_ j) f : R^o)) @ \oo --> (radon_value V f : R^o))
  (mass_bound : forall j, (V_ j setT <= M%:E)%E).

Lemma menne_multilayer_integral_limit_on_open (U : set X) :
  open U -> (\forall j \near \oo, (total_first_variation (V_ j) U <= C%:E)%E) ->
  is_local_integral_varifold (restriction U V).
Proof.
move=> open_U eventual_variation.
have [N _ earlier] := eventual_variation.
pose phi j := (N+j)%N.
have tests f : compactly_supported_continuous_functions f ->
    (fun j => (radon_value (V_ (phi j)) f : R^o)) @ \oo --> (radon_value V f : R^o).
  move=> compact_f B near_B.
  have [J _ before] := @converges f compact_f B near_B.
  exists J=> // j /= Jj; apply: before.
  exact: leq_trans Jj (leq_addl N j).
have tests_local := @allard_ambient_open_restrict_weak R n k.+1 U (fun j => V_ (phi j)) V
  open_U (fun j => (integral (phi j)).1) is_V tests.
have weak_local := (@allard_2_6_2_b R (L U) (fun j => restriction U (V_ (phi j))) (restriction U V)).2 tests_local.
have cover : U = \bigcup_(j : nat) U.
  by apply/seteqP; split=> x; [move=> Ux; exists 0%N|move=> [j _ Ux]].
have mass j : (weight U (restriction U (V_ (phi j))) U <= M%:E)%E.
  rewrite /local_varifold_weight varifold_weightE allard_ambient_open_restrict_ambient setIid.
  exact: le_trans (@measure_mono R GB (V_ (phi j)) (varifold_measure (integral (phi j)).1) _ _ (subsetT _)) (mass_bound _).
have bound j : (variation U (restriction U (V_ (phi j))) U <= C%:E)%E.
  apply: le_trans (@allard_ambient_open_restrict_variation_le R n k.+1 U (V_ (phi j)) U open_U (integral (phi j)).1) _.
  exact: (earlier (phi j) (leq_addr j N)).
have members j : @allard_6_4_set R n k.+1 U (fun _ => U) (fun _ => M+C) (restriction U (V_ (phi j))).
  split; first exact: allard_ambient_open_restrict_integral open_U (integral (phi j)).
  by move=> i; rewrite EFinD; exact: leeD (mass j) (bound j).
exact (@allard_6_4_integral_weak_closure R n k U (fun _ => U) (fun _ => M+C)
  dimension open_U (fun _ => open_U) (fun _ x H => H) cover (fun _ => addr_ge0 M0 C0)
  (fun j => restriction U (V_ (phi j))) (restriction U V) members
  (allard_ambient_open_restrict_varifold open_U is_V) weak_local).
Qed.

Theorem menne_multilayer_integral_local_limit (U : set X) :
  open U ->
  (forall (B K : set X), open B -> compact K -> B `<=` K -> K `<=` U ->
    \forall j \near \oo, (total_first_variation (V_ j) B <= C%:E)%E) ->
  is_local_integral_varifold (restriction U V).
Proof.
move=> open_U eventually.
have [K [O [compact_K open_O increasing cover]]] := @open_set_compact_exhaustion R n U open_U.
pose nu := restriction U V.
have is_nu := allard_ambient_open_restrict_varifold open_U is_V.
apply: (@allard_6_4_local_integral_from_cuts R n k.+1 U nu K O is_nu compact_K open_O cover).
move=> j.
have [D _ cover_D] := @compact_open_finite_cover X _ ([set: nat]) O (K j)
  (compact_K j).1 (fun i _ => (open_O i).1) (subset_trans (compact_K j).2 cover).
pose i := \max_(v <- D) v.
have included : K j `<=` O i.
  move=> x Kx; have [l Dl Ol] := cover_D x Kx.
  have li : (l <= i)%N by apply: leq_bigmax_seq=> //.
  exact: (increasing l i li x Ol).
have local_integral := menne_multilayer_integral_limit_on_open (open_O i).1
  (eventually (O i) (K i) (open_O i).1 (compact_K i).1 (open_O i).2 (compact_K i).2).
have integral_cut := @allard_local_integral_cut R n k.+1 (O i) (restriction (O i) V) (K j)
  (open_O i).1 (compact_K j).1 included local_integral.
have equal_cut (B : set X) : K j `<=` B ->
    @allard_local_base_cut R n k.+1 B (restriction B V) (K j) = measure_restrict V (pi @^-1` K j).
  move=> K_B; apply: funext=> A.
  rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward /measure_restrict -preimage_setI.
  change (allard_local_to_ambient (restriction B V) ((pi @^-1` K j) `&` A) = V ((pi @^-1` K j) `&` A)).
  rewrite allard_ambient_open_restrict_ambient setIidl //.
  by move=> z [near _]; exact: K_B _ near.
by rewrite (equal_cut U (compact_K j).2) -(equal_cut (O i) included).
Qed.

End MultilayerLocalLimit.

Section MultilayerStationaryLimitOnOpen.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Variables (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) (b : nat -> R).

Theorem menne_multilayer_stationary_local_limit (U : set X) :
  open U -> is_varifold V ->
  (forall f : GB -> R, compactly_supported_continuous_functions f ->
    (fun j => (radon_value (V_ j) f : R^o)) @ \oo --> (radon_value V f : R^o)) ->
  (fun j => (b j : R^o)) @ \oo --> (0 : R^o) ->
  (forall (B K : set X), open B -> compact K -> B `<=` K -> K `<=` U ->
    \forall j \near \oo, (total_first_variation (V_ j) B <= (b j)%:E)%E) ->
  is_stationary_in V U.
Proof.
move=> open_U is_V tests b_zero variation_bound.
have [K [O [compact_K open_O _ cover]]] := @open_set_compact_exhaustion R n U open_U.
have stationary j : is_stationary_in V (O j).
  exact: (@menne_weak_limit_stationary R k n V_ V (O j) b is_V (open_O j).1 tests b_zero
    (variation_bound (O j) (K j) (open_O j).1 (compact_K j).1 (open_O j).2 (compact_K j).2)).
have measure_var := total_first_variation_is_measure is_V.
have null_union := @measure_null_countable_union R X nat _ measure_var setT O
  (countableP _) (fun j _ => stationary j).
exact: (@measure_null_subset R X _ measure_var U _ cover null_union).
Qed.

End MultilayerStationaryLimitOnOpen.
