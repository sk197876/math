(** Menne (2010), proof of Lemma 3.6, p. 382. Translate the
    components separately. Place their representatives on a line
    normal to the comparison plane, with enough separation to keep
    the unit balls apart and preserve the transverse inequality. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom DualMapHaarMeasure RealNormUP HilbertFormCompactness InnerNormalization.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectionGapDecomposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerRelocation.
Variables (R : realType) (n k : nat) (I J : Type).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Variables (a : I -> E) (component : I -> J) (root_point : J -> E) (label : J -> R).

Lemma menne_multilayer_unit_normal : (k < n)%N -> exists v : E, N v = 1 /\ P v = 0.
Proof.
move=> codimension.
pose normal := orthogonal_projector_perp P.
have hP := projection_grassmannP T.
have [x nonzero] : exists x, normal x != 0.
  apply: contrapT=> impossible.
  have normal_zero : normal = 0.
    apply: hom_ext=> x; rewrite hom_zeroE; apply/eqP.
    case equal : (normal x == 0)=> //.
    by exfalso; apply: impossible; exists x; rewrite equal.
  have [_ _ trace] := orthogonal_projector_perp_is_orthogonal_projector (ltnW codimension) hP.
  by move/eqP: trace; rewrite -/normal normal_zero linear0 eq_sym pnatr_eq0 subn_eq0 leqNgt codimension.
exists (inner_normalize IP (normal x)); split; first exact: inner_normalize_norm nonzero.
have zero : P (normal x) = 0 := orthogonal_projector_perp_annihilates hP x.
rewrite /inner_normalize -(hom_as_linearE P ((N (normal x))^-1 *: normal x)) linearZ.
rewrite (hom_as_linearE P (normal x)) zero.
exact: (@scaler0 R [the lmodType R of E] (N (normal x))^-1).
Qed.

Theorem menne_3_6_relocate_transverse_centres (s D M : R) (v : E) :
  0 < s -> 0 <= D -> N v = 1 -> P v = 0 ->
  (forall j, 0 <= label j <= M) -> (forall j h, j <> h -> 1 <= `|label h-label j|) ->
  (forall i, N (a i-root_point (component i)) <= D) ->
  (forall i j, N (P (a j-a i)) <= s*N (a j-a i)) ->
  let L := 2+2*D+2*D/s in
  exists shift : J -> E, 0 < L /\
    let b i := a i + shift (component i) in
    (forall i, N (b i) <= D+L*M) /\
    (forall i j, N (P (b j-b i)) <= s*N (b j-b i)) /\
    (forall i j, component i <> component j -> 2 <= N (b j-b i)).
Proof.
move=> s0 D0 unit_v normal_v label_bounds separated centred slopes.
pose L := 2+2*D+2*D/s.
have ratio0 : 0 <= 2*D/s := divr_ge0 (mulr_ge0 (ler0n R 2) D0) (ltW s0).
have L0 : 0 < L by rewrite /L; lra.
pose shift j := (L*label j) *: v-root_point j.
pose b i := a i+shift (component i).
pose residual i := a i-root_point (component i).
have coord i : b i = residual i+(L*label (component i))*:v.
  by rewrite /b /shift /residual addrA addrAC.
have laws := projection_grassmannP T.
have nonexpand u := (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent laws)
  (orthogonal_projector_symmetric laws) u).1.
have norm_laws := (inner_norm_real_norm IP).1.
have proj_add u w : P (u+w) = P u+P w.
  by rewrite -(hom_as_linearE P) linearD !hom_as_linearE.
have proj_scale t : P (t*:v) = 0.
  rewrite -(hom_as_linearE P (t*:v)) linearZ (hom_as_linearE P v) normal_v.
  exact: (@scaler0 R [the lmodType R of E] t).
have diff i j : b j-b i = residual j-residual i+(L*(label (component j)-label (component i)))*:v.
  by rewrite !coord opprD addrACA -scalerBl -mulrBr.
have residual_bound i j : N (residual j-residual i) <= 2*D.
  have compare := real_seminorm_triangle norm_laws (residual j) (-(residual i)).
  rewrite inner_normN in compare.
  apply: le_trans compare _.
  have twice : D+D = 2*D by ring.
  rewrite -twice.
  exact: (lerD (centred j) (centred i)).
have far i j : component i <> component j -> 2+2*D/s <= N (b j-b i).
  move=> different.
  pose axis := (L*(label (component j)-label (component i)))*:v.
  have axis_large : L <= N axis.
    rewrite /axis inner_normZ unit_v mulr1 normrM (ger0_norm (ltW L0)).
    by move: (@ler_wpM2l R L (ltW L0) _ _ (separated _ _ different)); rewrite mulr1.
  have triangle := real_seminorm_triangle norm_laws (b j-b i) (-(residual j-residual i)).
  have identity : (b j-b i)-(residual j-residual i) = axis.
    by rewrite diff /axis addrAC subrr add0r.
  rewrite identity inner_normN in triangle.
  have bound := residual_bound i j.
  have below := le_trans axis_large (le_trans triangle (lerD (lexx _) bound)).
  have identity_L : L-2*D = 2+2*D/s by rewrite /L; ring.
  by rewrite -identity_L lerBlDr.
exists shift; split; first exact: L0.
change ((forall i, N (b i) <= D+L*M) /\ (forall i j, N (P (b j-b i)) <= s*N (b j-b i)) /\
  (forall i j, component i <> component j -> 2 <= N (b j-b i))).
split.
- move=> i; rewrite coord.
  have compare := real_seminorm_triangle norm_laws (residual i) ((L*label (component i))*:v).
  have /andP[label0 label_M] := label_bounds (component i).
  have magnitude : N ((L*label (component i))*:v) = L*label (component i).
    by rewrite inner_normZ unit_v mulr1 (ger0_norm (mulr_ge0 (ltW L0) label0)).
  rewrite magnitude in compare.
  exact: le_trans compare (lerD (centred i) (@ler_wpM2l R L (ltW L0) _ _ label_M)).
split; last by move=> i j different; apply: le_trans _ (far i j different); rewrite lerDl.
move=> i j; case: (pselect (component i = component j))=> [same|different].
- by rewrite /b same opprD addrACA subrr addr0; exact: slopes.
- have upper : N (P (b j-b i)) <= 2*D.
    rewrite diff proj_add proj_scale addr0.
    exact: le_trans (nonexpand _) (residual_bound i j).
  have scale : 2*D/s <= N (b j-b i).
    have added := lerD (ler0n R 2) (lexx (2*D/s)).
    rewrite add0r in added.
    exact: le_trans added (far i j different).
  apply: le_trans upper _.
  by rewrite [leRHS]mulrC -ler_pdivrMr.
Qed.

End MultilayerRelocation.
