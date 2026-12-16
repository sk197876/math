(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–388.
    Translate each unit-ball component along with its centres and
    shifted cones. Preserve the ball and cone weights and transfer the
    variation, tilt and additional-point bounds to the translated sum. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls CoveringFamilyUP CompactSupportFunctionUP EuclideanClosedBallCompact
  MeasureUP MeasureBasic HilbertFormCompactness RealNormUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardFirstVariationFunctional AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerBallComponents MultilayerRelocatedComponents
  MultilayerRelocatedMass MultilayerTranslatedSum MultilayerTranslatedTilt MultilayerTiltMeasure MultilayerUnionBounds
  MultilayerRelocatedConeMass MultilayerHeightComponentPlacement MultilayerHeightClosedMass MultilayerHeightPointTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightRelocation.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B y r := (@metric_open_ball R X y r).
Local Notation K y r := (@metric_closed_ball R X y r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation C F r := (\bigcup_(x in [set` F]) K x r).
Variables (F : {fset X}) (T : projection_grassmann R n k) (V : set GB -> \bar R) (zeta : E).
Local Notation P := (set_val T : Hom E E).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation J := [the finType of (F : Type)].
Local Notation count := (#|J|).
Local Notation index := (@enum_val J predT).
Local Notation H := (@menne_component_ball_union R X F).
Variables (Q : nat) (s d t bvar btilt : R).
Local Notation cone x z := (@menne_cone_part R k l T s x z t).
Local Notation A F := (\bigcup_(x in [set` F]) cone x (x+zeta)).

Theorem menne_3_12_relocate_parallel_height_data :
  (k < n)%N -> 0 < t -> d+t <= 1 -> F != fset0 -> (#|`F| <= Q)%N ->
  is_integral_varifold V -> (V setT < +oo)%E -> 0 <= bvar -> 0 <= btilt ->
  (forall x y, x \in F -> y \in F -> P (y-x) = 0) -> N zeta <= d ->
  (forall x, x \in F -> (total_first_variation V (B x 1) <= bvar%:E)%E) ->
  (forall x, x \in F -> (menne_tilt_measure T V (B x 1) <= btilt%:E)%E) ->
  let D := 2*Q%:R in let L := D+(2+2*D)*Q%:R+1 in
  exists (G : {fset X}) (W : set GB -> \bar R),
    [ /\ [ /\ G != fset0, #|`G| = #|`F|, (forall x, x \in G -> P x = 0) &
          forall x, x \in G -> mdist (0:X) x <= L /\ mdist (0:X) (x+zeta : X) <= L ],
      is_integral_varifold W /\ W setT = varifold_weight V (U F 1),
      [ /\ (forall p, p <= 1 -> varifold_weight W (U G p) = varifold_weight V (U F p)),
        (forall p, 0 <= p < 1 -> varifold_weight W (C G p) = varifold_weight V (C F p)) &
        varifold_weight W (A G) = varifold_weight V (A F) ],
      (total_first_variation W (U G 1) <= (Q%:R*bvar)%:E)%E /\
        (forall g : GB -> R, compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
          radon_value W (fun z => g z*mdist T z.2) <= Q%:R*(Q%:R*btilt)) &
      forall (y : X) (x : F) (h slope : R), 0 <= slope -> mdist (val x) y <= 1/2 ->
        (forall z, z \in F -> h <= mdist z y /\ N (P (y-z)) < slope*N (y-z)) ->
        exists (y' : X) (x' : X),
          [ /\ x' \in G, mdist x' y' = mdist (val x) y,
            (forall z, z \in G -> h <= mdist z y' /\ N (P (y'-z)) < slope*N (y'-z)) &
            forall p, p < 1/2 -> varifold_weight W (K y' p) = varifold_weight V (K y p) ] ].
Proof.
move=> codimension t0 radius nonempty card_F integral_V finite_V bvar0 btilt0 flat length_zeta variation tilt D L.
have [shift [bounded flat_b separate_b]] := @menne_3_12_parallel_component_placement R n k F T Q codimension card_F flat.
pose a (i : F) : X := val i.
pose b (i : F) : X := a i+shift (root i).
pose f (i : F) : X := a i+zeta.
pose f' (i : F) : X := b i+zeta.
have Fa i : a i \in F := valP i.
have separate_a : forall i j, root i <> root j -> 2 <= mdist (a i) (a j).
  exact: (@menne_original_component_separation R X F).
have injective_b : injective b.
  move=> i j equal; case: (pselect (root i = root j))=> [same|different].
  - apply: val_inj.
    have translates : (a i+shift (root j) : E) = a j+shift (root j) by move: equal; rewrite /b same.
    by move: (congr1 (fun z : E => z-shift (root j)) translates); rewrite !addrK.
  - have apart : 2 <= mdist (b i) (b j) := separate_b i j different.
    by move: apart; rewrite equal mdistxx leNgt ltr0n.
pose I : {fset J} := seq_fset tt (enum J).
pose G : {fset X} := [fset b i | i in I]%fset.
have all_I (i : F) : i \in I by rewrite /I seq_fsetE mem_enum inE.
have mem_b (i : F) : b i \in G by apply/imfsetP; exists i=> //; exact: all_I.
have /fset0Pn [x Fx] := nonempty.
have nonempty_G : G != fset0 by apply/fset0Pn; exists (b (Sub x Fx)); exact: mem_b.
have size_I : #|`I| = #|`F| by rewrite /I size_seq_fset (undup_id (enum_uniq J)) -cardE -cardfE.
pose indices := mem_fin (fin_finpred I).
have enumeration : perm_eq (enum_finmem indices) I.
  apply: uniq_perm; [exact: enum_finmem_uniq | exact: fset_uniq |].
  by move=> i; rewrite enum_finmemE.
have card_G : #|`G| = #|`F|.
  rewrite /G card_imfset; last exact: injective_b.
  by rewrite (perm_size enumeration) size_I.
have union_a p : (\bigcup_(i : F) B (a i) p) = U F p.
  apply/seteqP; split=> z.
  - by move=> [i _ close]; exists (a i)=> //; exact: Fa.
  - by move=> [y Fy close]; exists (Sub y Fy : F).
have union_b p : (\bigcup_(i : F) B (b i) p) = U G p.
  apply/seteqP; split=> z.
  - by move=> [i _ close]; exists (b i)=> //; exact: mem_b.
  - by move=> [y /imfsetP[i _ equal] close]; subst y; exists i.
have cone_a : (\bigcup_(i : F) cone (a i) (f i)) = A F.
  apply/seteqP; split=> z.
  - by move=> [i _ inside]; exists (a i)=> //; exact: Fa.
  - by move=> [y Fy inside]; exists (Sub y Fy : F).
have cone_b : (\bigcup_(i : F) cone (b i) (f' i)) = A G.
  apply/seteqP; split=> z.
  - by move=> [i _ inside]; exists (b i)=> //; exact: mem_b.
  - by move=> [y /imfsetP[i _ equal] inside]; subst y; exists i.
pose O (i : 'I_count) := H a (index i) 1.
pose shift' (i : 'I_count) := shift (index i).
pose W := @menne_translated_sum R n k count O shift' V.
have open_O i : open (O i) := @menne_component_ball_union_open R X F a (index i) 1.
have integral_W := @menne_3_6_translated_sum_integral R n k count O shift' V open_O integral_V finite_V.
have agrees p : p <= 1 -> varifold_weight W (U G p) = varifold_weight V (U F p).
  move=> p1; rewrite -union_a -union_b.
  exact: (@menne_3_6_relocated_union_mass R n k F a shift V p integral_V.1 p1 separate_a separate_b).
have total : W setT = varifold_weight V (U F 1).
  have total_mass := @menne_3_6_relocated_total_mass R n k F a shift V.
  change (W setT = varifold_weight W (\bigcup_(i : F) B (b i) 1)) in total_mass.
  by move: total_mass; rewrite union_b agrees ?lexx.
have cones : varifold_weight W (A G) = varifold_weight V (A F).
  rewrite -cone_a -cone_b.
  have displacement i : N (f i-a i) <= d by rewrite /f addrAC subrr add0r.
  have transformed : f' = (fun i => (f i+shift (root i) : X)).
    by apply: funext=> i; rewrite /f' /f /b addrAC.
  rewrite transformed.
  exact: (@menne_3_11_relocated_cone_union_weight R k l T s d t F a f shift V integral_V.1 radius
    displacement separate_a separate_b).
have component i : @menne_translated_component R n count O shift' i = H b (index i) 1.
  apply/seteqP; split=> y.
  - move=> on_O.
    have preimage : ((fun z : X => (z+shift' i : X)) @^-1` H b (index i) 1) (y-shift' i).
      by rewrite (@menne_3_6_translated_component_preimage_balls R n F a shift (index i) 1).
    by move: preimage; rewrite /preimage /mkset /= subrK.
  - move=> near.
    rewrite /menne_translated_component /mkset /O.
    rewrite -(@menne_3_6_translated_component_preimage_balls R n F a shift (index i) 1).
    by rewrite /preimage /mkset /= subrK.
have disjoint j i : j <> i -> @menne_translated_component R n count O shift' j `&`
    @menne_translated_component R n count O shift' i = set0.
  move=> different; rewrite !component.
  apply: (@menne_component_ball_union_disjoint R X F b 1 (lexx 1) separate_b).
  by move=> equal; apply: different; exact: enum_val_inj equal.
have variation' y : y \in G -> (total_first_variation W (B y 1) <= bvar%:E)%E.
  move=> /imfsetP[i _ equal]; subst y.
  pose j := enum_rank (root i).
  have root_j : index j = root i by rewrite /j enum_rankK.
  have inside : B (b i) 1 `<=` @menne_translated_component R n count O shift' j.
    by rewrite component root_j; move=> y close; exists i=> //; rewrite /mkset eqxx.
  have old_ball : (fun y : X => (y+shift' j : X)) @^-1` B (b i) 1 = B (a i) 1.
    rewrite /shift' root_j /b; apply/seteqP; split=> y;
      by rewrite /preimage /metric_open_ball /mkset /= !inner_metric_distanceE opprD addrACA addrN addr0.
  have bound := @menne_3_6_translated_sum_variation R n k count O shift' V j (B (b i) 1)
    open_O integral_V finite_V (disjoint j) (@metric_open_ball_open R X (b i) 1) inside.
  by rewrite old_ball in bound; exact: le_trans bound (variation _ (Fa i)).
have card_GQ : (#|`G| <= Q)%N by rewrite card_G.
have union_variation := @menne_multilayer_finite_union_bound R X G (total_first_variation W) (U G 1)
  bvar Q (total_first_variation_is_measure integral_W.1) bvar0 card_GQ (subset_refl _) variation'.
have [measure_tilt _] := menne_tilt_measure_radon T integral_V.1.
have piece_tilt i : (menne_tilt_measure T V (O i) <= (Q%:R*btilt)%:E)%E.
  apply: (@menne_multilayer_finite_union_bound R X F (menne_tilt_measure T V) (O i)
    btilt Q measure_tilt btilt0 card_F _ tilt).
  by move=> y [j _ close]; exists (a j)=> //; exact: Fa.
have [measure_V radon_V] := allard_3_1 integral_V.1.
have [measure_W radon_W] := allard_3_1 integral_W.1.
have compact_balls y p (_ : 0 <= p) := @euclidean_closed_metric_ball_compact R n y p.
have d1 : d <= 1 by apply: le_trans _ radius; rewrite lerDl ltW.
have zeta1 : N zeta <= 1 := le_trans length_zeta d1.
exists G, W; split.
- split=> //.
  + by move=> y /imfsetP[i _ equal]; subst y; exact: flat_b.
  + move=> y /imfsetP[i _ equal]; subst y; rewrite !inner_metric_distanceE !sub0r !inner_normN.
    split; first by apply: le_trans (bounded i) _; rewrite /L lerDl ler01.
    exact: (le_trans (real_seminorm_triangle (inner_norm_real_norm IP).1 _ _) (lerD (bounded i) zeta1)).
- by split.
- split=> // p range.
  exact: (@menne_3_12_relocated_closed_mass R X compact_balls F G (varifold_weight V) (varifold_weight W) p
    nonempty nonempty_G range measure_V radon_V measure_W radon_W agrees).
- split; first exact: union_variation.
  move=> g compact_g unit_g.
  apply: le_trans (@menne_3_6_translated_sum_tilt_test R k l count O shift' V T g (fun _ => Q%:R*btilt)
    open_O integral_V finite_V piece_tilt compact_g unit_g) _.
  rewrite sumr_const card_ord -(@mulr_natl R (Q%:R*btilt) count).
  apply: (@ler_wpM2r R _ (mulr_ge0 (ler0n R Q) btilt0)).
  by rewrite ler_nat -cardfE.
- move=> y i h slope slope0 near original.
  pose j := enum_rank (root i).
  have root_j : index j = root i by rewrite /j enum_rankK.
  pose y' := (y+shift (root i) : X).
  have [distance separation] := @menne_3_12_relocated_point_separation R n k F F T a root shift i y h slope
    slope0 near (fun z => original (a z) (Fa z)) flat_b separate_b.
  exists y', (b i); split.
  + exact: mem_b.
  + exact: distance.
  + by move=> z /imfsetP[q _ equal]; subst z; exact: separation.
  + move=> p p_bound.
    have inside : K y p `<=` O j.
      rewrite /O root_j; move=> z close; exists i; first by rewrite /mkset eqxx.
      change (is_true (mdist (a i) z < 1)).
      have triangle := metric_triangle (a i) y z.
      change (is_true (mdist y z <= p)) in close.
      lra.
    have weight := @menne_3_12_component_closed_ball_mass R n k count O shift' V j y p integral_V.1 (disjoint j) inside.
    by move: weight; rewrite /shift' root_j.
Qed.

End MultilayerHeightRelocation.
