(** Menne (2010), proof of Lemma 3.6, p. 382. Translate the
    components of the unit ball union into a fixed ball. The
    lower mass estimates persist, and the variation and the
    tilt remain small by the finite bound on the centre set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP CompactSupportFunctionUP MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardFirstVariationFunctional AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerBallComponents MultilayerRelocatedComponents
  MultilayerRelocatedMass MultilayerTranslatedSum MultilayerTranslatedTilt MultilayerTiltMeasure MultilayerUnionBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitRelocation.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation U S u := (\bigcup_(x in [set` S]) B x u).
Variables (F : {fset X}) (T : projection_grassmann R n k) (V : set GB -> \bar R).
Local Notation P := (set_val T : Hom E E).
Local Notation J := [the finType of (F : Type)].
Local Notation count := (#|J|).
Local Notation index := (@enum_val J predT).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation C := (@menne_component_ball_union R X F).

Theorem menne_3_6_unit_relocation (Q : nat) (s bvar btilt : R) :
  (k < n)%N -> 0 < s -> F != fset0 -> (#|`F| <= Q)%N ->
  is_integral_varifold V -> (V setT < +oo)%E -> 0 <= bvar -> 0 <= btilt ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x, x \in F -> (total_first_variation V (B x 1) <= bvar%:E)%E) ->
  (forall x, x \in F -> (menne_tilt_measure T V (B x 1) <= btilt%:E)%E) ->
  let D := (2:R)*Q%:R in
  let L := D+(2+2*D+2*D/s)*Q%:R in
  exists (F' : {fset X}) (W : set GB -> \bar R),
    [ /\ F' != fset0 /\ (#|` F' | <= Q)%N /\ [set` F'] `<=` metric_closed_ball (0:X) L,
      (forall x y, x \in F' -> y \in F' -> N (P (y-x)) <= s*N (y-x)),
      is_integral_varifold W /\ W setT = varifold_weight V (U F 1),
      (forall p, p <= 1 -> varifold_weight W (U F' p) = varifold_weight V (U F p)) &
      (total_first_variation W (U F' 1) <= (Q%:R*bvar)%:E)%E /\
      forall f : GB -> R, compactly_supported_continuous_functions f -> (forall z, 0 <= f z <= 1) ->
        radon_value W (fun z => f z*mdist T z.2) <= Q%:R*(Q%:R*btilt) ].
Proof.
move=> codimension s0 nonempty card_F integral_V finite_V bvar0 btilt0 slope variation tilt D L.
have [shift [bounded slope' separated]] := @menne_3_6_bounded_relocation R n k F T s Q
  codimension s0 card_F (fun i j => slope _ _ (valP i) (valP j)).
pose a (i : F) : X := val i.
pose b (i : F) : X := a i+shift (root i).
pose I : {fset J} := seq_fset tt (enum J).
pose F' : {fset X} := [fset b i | i in I]%fset.
pose O (i : 'I_count) := C a (index i) 1.
pose d (i : 'I_count) := shift (index i).
pose W := @menne_translated_sum R n k count O d V.
have all_I (i : F) : i \in I by rewrite /I seq_fsetE mem_enum inE.
have mem_b (i : F) : b i \in F' by apply/imfsetP; exists i=> //; exact: all_I.
have nonempty' : F' != fset0.
  have /fset0Pn [x Fx] := nonempty.
  by apply/fset0Pn; exists (b (Sub x Fx)); exact: mem_b.
have size_I : #|`I| = #|`F|.
  by rewrite /I size_seq_fset (undup_id (enum_uniq J)) -cardE -cardfE.
have card' : (#|`F'| <= Q)%N.
  pose indices := mem_fin (fin_finpred I).
  have count_le : (#|`F'| <= size (enum_finmem indices))%N.
    exact (@leq_imfset_card imfset_key _ _ b indices).
  apply: leq_trans count_le _.
  have enumeration : perm_eq (enum_finmem indices) I.
    apply: uniq_perm; first exact: enum_finmem_uniq.
    - exact: fset_uniq.
    - by move=> i; rewrite enum_finmemE.
  by rewrite (perm_size enumeration) size_I.
have union_a p : (\bigcup_(i : F) B (a i) p) = U F p.
  apply/seteqP; split=> z.
  - by move=> [i _ close]; exists (val i)=> //; exact: valP.
  - by move=> [x Fx close]; exists (Sub x Fx : F).
have union_b p : (\bigcup_(i : F) B (b i) p) = U F' p.
  apply/seteqP; split=> z.
  - by move=> [i _ close]; exists (b i)=> //; exact: mem_b.
  - move=> [x in_F' close].
    change (is_true (x \in F')) in in_F'.
    move/imfsetP: in_F'=> [i _ equal].
    by subst x; exists i.
have separate_a : forall i j, root i <> root j -> 2 <= mdist (a i) (a j).
  exact: (@menne_original_component_separation R X F).
have separate_b i j : root i <> root j -> 2 <= mdist (b i) (b j).
  by move=> different; rewrite metric_sym inner_metric_distanceE; exact: separated.
have open_O i : open (O i) := @menne_component_ball_union_open R X F a (index i) 1.
have integral_W := @menne_3_6_translated_sum_integral R n k count O d V open_O integral_V finite_V.
have agreement p : p <= 1 -> varifold_weight W (U F' p) = varifold_weight V (U F p).
  move=> p1; rewrite -union_a -union_b.
  exact: (@menne_3_6_relocated_union_mass R n k F a shift V p integral_V.1 p1 separate_a separate_b).
have total : W setT = varifold_weight V (U F 1).
  have total_mass := @menne_3_6_relocated_total_mass R n k F a shift V.
  change (W setT = varifold_weight W (\bigcup_(i : F) B (b i) 1)) in total_mass.
  by move: total_mass; rewrite union_b agreement ?lexx.
have relocated i : @menne_translated_component R n count O d i = C b (index i) 1.
  apply/seteqP; split=> y.
  - move=> on_O.
    have preimage : ((fun x : X => (x+d i : X)) @^-1` C b (index i) 1) (y-d i).
      by rewrite (@menne_3_6_translated_component_preimage_balls R n F a shift (index i) 1).
    by move: preimage; rewrite /preimage /mkset /= subrK.
  - move=> near.
    rewrite /menne_translated_component /mkset /O.
    rewrite -(@menne_3_6_translated_component_preimage_balls R n F a shift (index i) 1).
    by rewrite /preimage /mkset /= subrK.
have variation' x : x \in F' -> (total_first_variation W (B x 1) <= bvar%:E)%E.
  move=> /imfsetP[i _ equal]; subst x.
  pose j := enum_rank (root i).
  have root_j : index j = root i by rewrite /j enum_rankK.
  have disjoint h : j <> h -> @menne_translated_component R n count O d j `&`
      @menne_translated_component R n count O d h = set0.
    move=> different; rewrite !relocated.
    apply: (@menne_component_ball_union_disjoint R X F b 1 (lexx 1) separate_b).
    by move=> equal; apply: different; exact: enum_val_inj equal.
  have inside : B (b i) 1 `<=` @menne_translated_component R n count O d j.
    by rewrite relocated root_j; move=> y close; exists i=> //; rewrite /mkset eqxx.
  have old_ball : (fun y : X => (y+d j : X)) @^-1` B (b i) 1 = B (a i) 1.
    rewrite /d root_j /b; apply/seteqP; split=> y;
      by rewrite /preimage /metric_open_ball /mkset /= !inner_metric_distanceE opprD addrACA addrN addr0.
  have bound := @menne_3_6_translated_sum_variation R n k count O d V j (B (b i) 1)
    open_O integral_V finite_V disjoint (@metric_open_ball_open R X (b i) 1) inside.
  by rewrite old_ball in bound; exact: le_trans bound (variation _ (valP i)).
have union_variation := @menne_multilayer_finite_union_bound R X F' (total_first_variation W) (U F' 1)
  bvar Q (total_first_variation_is_measure integral_W.1) bvar0 card' (subset_refl _) variation'.
have [measure_tilt _] := menne_tilt_measure_radon T integral_V.1.
have piece_tilt i : (menne_tilt_measure T V (O i) <= (Q%:R*btilt)%:E)%E.
  apply: (@menne_multilayer_finite_union_bound R X F (menne_tilt_measure T V) (O i)
    btilt Q measure_tilt btilt0 card_F _ tilt).
  by move=> z [j _ close]; exists (a j)=> //; exact: valP.
exists F', W; split.
- split; first exact: nonempty'.
  split; first exact: card'.
  move=> x in_F'.
  change (is_true (x \in F')) in in_F'.
  move/imfsetP: in_F'=> [i _ equal]; subst x.
  by rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN; exact: bounded.
- move=> x y /imfsetP[i _ equal_x] /imfsetP[j _ equal_y]; subst x y.
  exact: slope'.
- split; [exact: integral_W | exact: total].
- exact: agreement.
- split; first exact: union_variation.
  move=> f compact_f unit_f.
  apply: le_trans (@menne_3_6_translated_sum_tilt_test R k l count O d V T f (fun _ => Q%:R*btilt)
    open_O integral_V finite_V piece_tilt compact_f unit_f) _.
  rewrite sumr_const card_ord -(@mulr_natl R (Q%:R*btilt) count).
  apply: (@ler_wpM2r R _ (mulr_ge0 (ler0n R Q) btilt0)).
  have count_eq : count = #|`F| by rewrite -cardfE.
  by rewrite ler_nat count_eq.
Qed.

End UnitRelocation.
