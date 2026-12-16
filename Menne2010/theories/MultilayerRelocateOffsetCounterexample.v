(** Menne (2010), proof of Lemma 3.11, p. 384. Translate the
    unit-ball components. Keep the centre and its offset in the
    same translation, so that the cone-union mass agrees and
    the ball lower bounds and small variation persist. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP CompactSupportFunctionUP MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardFirstVariationFunctional AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerBallComponents MultilayerRelocatedComponents
  MultilayerRelocatedMass MultilayerTranslatedSum MultilayerTranslatedTilt MultilayerTiltMeasure MultilayerUnionBounds
  MultilayerOffsetRelocation MultilayerRelocatedConeMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerRelocateOffsetCounterexample.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation U S u := (\bigcup_(x in [set` S]) B x u).
Variables (F : {fset X}) (T : projection_grassmann R n k) (V : set GB -> \bar R) (f : X -> X).
Local Notation P := (set_val T : Hom E E).
Local Notation J := [the finType of (F : Type)].
Local Notation count := (#|J|).
Local Notation index := (@enum_val J predT).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation C := (@menne_component_ball_union R X F).
Variables (Q : nat) (s d t bvar btilt : R).
Local Notation cone x z := (@menne_cone_part R k l T s x z t).
Local Notation A S f := (\bigcup_(x in [set` S]) cone x (f x)).

Theorem menne_3_11_relocate_offset_counterexample :
  (k < n)%N -> 0 < s -> 0 < t -> d+t <= 1 -> F != fset0 -> (#|`F| <= Q)%N ->
  is_integral_varifold V -> (V setT < +oo)%E -> 0 <= bvar -> 0 <= btilt ->
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  (forall x y, x \in F -> y \in F -> N (P (f y-f x)) <= s*N (f y-f x)) ->
  (forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x) ->
  (forall x, x \in F -> (total_first_variation V (B x 1) <= bvar%:E)%E) ->
  (forall x, x \in F -> (menne_tilt_measure T V (B x 1) <= btilt%:E)%E) ->
  let D := (2:R)*Q%:R+1 in
  let L := D+(2+2*D+2*D/s)*Q%:R in
  exists (F' : {fset X}) (f' : X -> X) (W : set GB -> \bar R),
    [ /\ F' != fset0 /\ #|`F'| = #|`F| /\
        (forall x, x \in F' -> mdist (0:X) x <= L /\ mdist (0:X) (f' x) <= L),
      [ /\ (forall x y, x \in F' -> y \in F' -> N (P (y-x)) <= s*N (y-x)),
        (forall x y, x \in F' -> y \in F' -> N (P (f' y-f' x)) <= s*N (f' y-f' x)) &
        forall x, x \in F' -> N (f' x-x) <= d /\ P (f' x-x) = f' x-x ],
      is_integral_varifold W /\ W setT = varifold_weight V (U F 1),
      (forall p, p <= 1 -> varifold_weight W (U F' p) = varifold_weight V (U F p)) /\
        varifold_weight W (A F' f') = varifold_weight V (A F f) &
      (total_first_variation W (U F' 1) <= (Q%:R*bvar)%:E)%E /\
      forall g : GB -> R, compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
        radon_value W (fun z => g z*mdist T z.2) <= Q%:R*(Q%:R*btilt) ].
Proof.
move=> codimension s0 t0 radius nonempty card_F integral_V finite_V bvar0 btilt0 slope slope_f displacement variation tilt D L.
have [shift [separated relocated]] := @menne_3_11_bounded_offset_relocation R n k F T s Q codimension s0 card_F.
pose a (i : F) : X := val i.
pose af (i : F) : X := f (a i).
pose b (i : F) : X := a i+shift (root i).
pose bf (i : F) : X := af i+shift (root i).
have Fa i : a i \in F := valP i.
have [bounded_b slope_b] := relocated a (fun i => ltac:(by rewrite /a subrr inner_norm0 ler01))
  (fun i j => slope _ _ (Fa i) (Fa j)).
have d1 : d <= 1.
  apply: le_trans _ radius.
  by rewrite lerDl; exact: ltW t0.
have [bounded_bf slope_bf] := relocated af (fun i => le_trans (displacement _ (Fa i)).1 d1)
  (fun i j => slope_f _ _ (Fa i) (Fa j)).
have same_displacement i : (bf i-b i : E) = af i-a i.
  by rewrite /bf /b opprD addrACA addrN addr0.
have injective_b : injective b.
  move=> i j equal; case: (pselect (root i = root j))=> [same|different].
  - apply: val_inj.
    have translates : (a i+shift (root j) : E) = a j+shift (root j) by move: equal; rewrite /b same.
    by move: (congr1 (fun z : E => z-shift (root j)) translates); rewrite !addrK.
  - have distinct_mass := separated i j different.
    change ((val i+shift (root i) : E) = val j+shift (root j)) in equal.
    by rewrite equal subrr inner_norm0 leNgt ltr0n in distinct_mass.
have /fset0Pn [x Fx] := nonempty.
pose first : F := Sub x Fx.
have fibre y : exists i : F, forall j, b j = y -> i = j.
  case: (pselect (exists j : F, b j = y))=> [[i eqi]|absent].
  - by exists i=> j eqj; apply: injective_b; rewrite eqi eqj.
  - by exists first=> j eqj; exfalso; apply: absent; exists j.
have [back recovers] := choice fibre.
pose f' (y : X) := bf (back y).
have at_b i : f' (b i) = bf i by rewrite /f' (recovers (b i) i erefl).
pose I : {fset J} := seq_fset tt (enum J).
pose F' : {fset X} := [fset b i | i in I]%fset.
have all_I (i : F) : i \in I by rewrite /I seq_fsetE mem_enum inE.
have mem_b (i : F) : b i \in F' by apply/imfsetP; exists i=> //; exact: all_I.
have nonempty' : F' != fset0 by apply/fset0Pn; exists (b first); exact: mem_b.
have size_I : #|`I| = #|`F| by rewrite /I size_seq_fset (undup_id (enum_uniq J)) -cardE -cardfE.
pose indices := mem_fin (fin_finpred I).
have enumeration : perm_eq (enum_finmem indices) I.
  apply: uniq_perm; [exact: enum_finmem_uniq | exact: fset_uniq |].
  by move=> i; rewrite enum_finmemE.
have card' : #|`F'| = #|`F|.
  rewrite /F' card_imfset; last exact: injective_b.
  by rewrite (perm_size enumeration) size_I.
have separate_a : forall i j, root i <> root j -> 2 <= mdist (a i) (a j).
  exact: (@menne_original_component_separation R X F).
have separate_b i j : root i <> root j -> 2 <= mdist (b i) (b j).
  by move=> different; rewrite metric_sym inner_metric_distanceE; exact: separated.
have union_a p : (\bigcup_(i : F) B (a i) p) = U F p.
  apply/seteqP; split=> y.
  - by move=> [i _ close]; exists (a i)=> //; exact: Fa.
  - by move=> [z Fz close]; exists (Sub z Fz : F).
have union_b p : (\bigcup_(i : F) B (b i) p) = U F' p.
  apply/seteqP; split=> y.
  - by move=> [i _ close]; exists (b i)=> //; exact: mem_b.
  - by move=> [z /imfsetP[i _ equal] close]; subst z; exists i.
have cone_a : (\bigcup_(i : F) cone (a i) (af i)) = A F f.
  apply/seteqP; split=> y.
  - by move=> [i _ inside]; exists (a i)=> //; exact: Fa.
  - by move=> [z Fz inside]; exists (Sub z Fz : F).
have cone_b : (\bigcup_(i : F) cone (b i) (bf i)) = A F' f'.
  apply/seteqP; split=> y.
  - move=> [i _ inside]; exists (b i); first exact: mem_b.
    by rewrite at_b.
  - move=> [z /imfsetP[i _ equal] inside]; subst z; exists i=> //.
    by rewrite at_b in inside.
pose O (i : 'I_count) := C a (index i) 1.
pose d' (i : 'I_count) := shift (index i).
pose W := @menne_translated_sum R n k count O d' V.
have open_O i : open (O i) := @menne_component_ball_union_open R X F a (index i) 1.
have integral_W := @menne_3_6_translated_sum_integral R n k count O d' V open_O integral_V finite_V.
have agreement p : p <= 1 -> varifold_weight W (U F' p) = varifold_weight V (U F p).
  move=> p1; rewrite -union_a -union_b.
  exact: (@menne_3_6_relocated_union_mass R n k F a shift V p integral_V.1 p1 separate_a separate_b).
have total : W setT = varifold_weight V (U F 1).
  have total_mass := @menne_3_6_relocated_total_mass R n k F a shift V.
  change (W setT = varifold_weight W (\bigcup_(i : F) B (b i) 1)) in total_mass.
  by move: total_mass; rewrite union_b agreement ?lexx.
have cones : varifold_weight W (A F' f') = varifold_weight V (A F f).
  rewrite -cone_a -cone_b.
  exact: (@menne_3_11_relocated_cone_union_weight R k l T s d t F a af shift V integral_V.1 radius
    (fun i => (displacement _ (Fa i)).1) separate_a separate_b).
have component i : @menne_translated_component R n count O d' i = C b (index i) 1.
  apply/seteqP; split=> y.
  - move=> on_O.
    have preimage : ((fun z : X => (z+d' i : X)) @^-1` C b (index i) 1) (y-d' i).
      by rewrite (@menne_3_6_translated_component_preimage_balls R n F a shift (index i) 1).
    by move: preimage; rewrite /preimage /mkset /= subrK.
  - move=> near.
    rewrite /menne_translated_component /mkset /O.
    rewrite -(@menne_3_6_translated_component_preimage_balls R n F a shift (index i) 1).
    by rewrite /preimage /mkset /= subrK.
have variation' y : y \in F' -> (total_first_variation W (B y 1) <= bvar%:E)%E.
  move=> /imfsetP[i _ equal]; subst y.
  pose j := enum_rank (root i).
  have root_j : index j = root i by rewrite /j enum_rankK.
  have disjoint h : j <> h -> @menne_translated_component R n count O d' j `&`
      @menne_translated_component R n count O d' h = set0.
    move=> different; rewrite !component.
    apply: (@menne_component_ball_union_disjoint R X F b 1 (lexx 1) separate_b).
    by move=> equal; apply: different; exact: enum_val_inj equal.
  have inside : B (b i) 1 `<=` @menne_translated_component R n count O d' j.
    by rewrite component root_j; move=> y close; exists i=> //; rewrite /mkset eqxx.
  have old_ball : (fun y : X => (y+d' j : X)) @^-1` B (b i) 1 = B (a i) 1.
    rewrite /d' root_j /b; apply/seteqP; split=> y;
      by rewrite /preimage /metric_open_ball /mkset /= !inner_metric_distanceE opprD addrACA addrN addr0.
  have bound := @menne_3_6_translated_sum_variation R n k count O d' V j (B (b i) 1)
    open_O integral_V finite_V disjoint (@metric_open_ball_open R X (b i) 1) inside.
  by rewrite old_ball in bound; exact: le_trans bound (variation _ (Fa i)).
have card_F' : (#|`F'| <= Q)%N by rewrite card'.
have union_variation := @menne_multilayer_finite_union_bound R X F' (total_first_variation W) (U F' 1)
  bvar Q (total_first_variation_is_measure integral_W.1) bvar0 card_F' (subset_refl _) variation'.
have [measure_tilt _] := menne_tilt_measure_radon T integral_V.1.
have piece_tilt i : (menne_tilt_measure T V (O i) <= (Q%:R*btilt)%:E)%E.
  apply: (@menne_multilayer_finite_union_bound R X F (menne_tilt_measure T V) (O i)
    btilt Q measure_tilt btilt0 card_F _ tilt).
  by move=> y [j _ close]; exists (a j)=> //; exact: Fa.
exists F', f', W; split.
- split; first exact: nonempty'.
  split; first exact: card'.
  move=> y /imfsetP[i _ equal]; subst y; rewrite at_b !inner_metric_distanceE !sub0r !inner_normN.
  by split; [exact: bounded_b | exact: bounded_bf].
- split.
  + by move=> y z /imfsetP[i _ ei] /imfsetP[j _ ej]; subst y z; exact: slope_b.
  + by move=> y z /imfsetP[i _ ei] /imfsetP[j _ ej]; subst y z; rewrite !at_b; exact: slope_bf.
  + by move=> y /imfsetP[i _ equal]; subst y; rewrite at_b same_displacement; exact: displacement.
- by split.
- by split.
- split; first exact: union_variation.
  move=> g compact_g unit_g.
  apply: le_trans (@menne_3_6_translated_sum_tilt_test R k l count O d' V T g (fun _ => Q%:R*btilt)
    open_O integral_V finite_V piece_tilt compact_g unit_g) _.
  rewrite sumr_const card_ord -(@mulr_natl R (Q%:R*btilt) count).
  apply: (@ler_wpM2r R _ (mulr_ge0 (ler0n R Q) btilt0)).
  have count_eq : count = #|`F| by rewrite -cardfE.
  by rewrite ler_nat count_eq.
Qed.

End MultilayerRelocateOffsetCounterexample.
