(** Federer (1969), 4.3.20, p. 460. Intersect the two
    original currents by the zero slice of subtraction.
    The actual signed slice is the diagonal image of a
    unique locally flat current. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws EuclideanBlockLinearMaps CurrentEuclideanLinearSmooth
  CurrentSpaces CurrentDegreeTransport CurrentSupportLinearUnion CurrentSupportExtensionality
  FlatCurrentsUP FlatCurrentUnion MapSliceLocalFlat MapSliceSmoothLimit
  SliceLocalFibreSupport CurrentProperSupport
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentLocalSupportSectionRecovery CurrentAmbientCartesianProduct CurrentIntersectionMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionDefinition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation I i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i d := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation Spt i d := (@current_support R h2 i (Full i) (hFull i) d).
Local Notation Loc i d := (@is_locally_flat_current R h2 i d (Full i) (hFull i)).
Local Notation M := (n+n)%N.
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation lip s := (map_slice_smooth_local_lipschitz (current_euclidean_linear_smooth s (hFull _))).
Local Notation Proper i j d T s := (@is_current_proper_on_support R h2 i j d
  (Full i) (hFull i) (Full j) T s (I i)).
Local Notation Push i j d s T hT hp := (@CurrentLipschitzPushforward.value R h2 i j d
  (Full i) (Full j) (hFull i) (hFull j) s (I i) (lip s%function) T hT hp).
Local Notation Law i j d s T hT hp := (@CurrentLipschitzPushforward.laws R h2 i j d
  (Full i) (Full j) (hFull i) (hFull j) s (I i) (lip s%function) T hT hp).

(** Source for [current_intersection_diagonal_injective]: the
    uniqueness used in Federer 4.3.20, p. 460, by the
    section recovery of 4.1.15, pp. 371–373. *)
Lemma current_intersection_diagonal_injective d (A B : C n d)
    (hA : Loc n d A) (hB : Loc n d B)
    (hpA : Proper n M d A g) (hpB : Proper n M d B g) :
  Push n M d g A hA hpA = Push n M d g B hB hpB -> A = B.
Proof.
move=> hEq.
have [hPA [hQA eA]] := @current_local_support_section_recovery R h2 n M d
  g p (lip g) (lip p) A hA (fun x _ => current_intersection_diagonal_section x).
have [hPB [hQB eB]] := @current_local_support_section_recovery R h2 n M d
  g p (lip g) (lip p) B hB (fun x _ => current_intersection_diagonal_section x).
have hEq' : Push n M d g A hA hPA = Push n M d g B hB hPB.
  by rewrite (Prop_irrelevance hPA hpA) (Prop_irrelevance hPB hpB).
rewrite -eA -eB.
exact: (@current_lipschitz_pushforward_congruence R h2 M n d (Full M) (Full n)
  (hFull M) (hFull n) p (I M) (lip p) _ _
  (Law n M d g A hA hPA).1 (Law n M d g B hB hPB).1 hQA hQB hEq').
Qed.

Variables k l d : nat.
Variable e : (k+l = d+n)%N.
Local Notation sign := ((-1:R)^+((n+k) * l)%N).
Local Notation Product S T := (@current_degree_transport R h2 M (Full M) (hFull M)
  (k+l)%N (d+n)%N e (@current_ambient_cartesian_product R h2 n n k l S T)).

(** Source for [is_current_intersection]: the signed zero
    slice equation defining the intersection, Federer 4.3.20,
    p. 460. Use the parity-equivalent natural exponent (n+k)l
    for (n-k)l. The product and slice are the original currents. *)
Definition is_current_intersection (S : C n k) (T : C n l)
    (hPair : Loc M (d+n) (Product S T)) (Z : C M d) (Q : C n d) : Prop :=
  @is_map_slice_local_at R h2 M n d (Full M) (hFull M) f (lip f)
    (Product S T) hPair 0 Z /\ Loc M d Z /\
  exists (hQ : Loc n d Q) (hp : Proper n M d Q g), Push n M d g Q hQ hp = sign *: Z.

(** Source for [federer_4_3_20_intersection]: existence and
    uniqueness of the signed intersection of a pair of locally
    flat currents in Federer 4.3.20, p. 460. The dimensional
    relation is [k+l=d+n]. *)
Theorem federer_4_3_20_intersection (S : C n k) (T : C n l)
    (hPair : Loc M (d+n) (Product S T)) (Z : C M d) :
  @is_map_slice_local_at R h2 M n d (Full M) (hFull M) f (lip f)
    (Product S T) hPair 0 Z ->
  Loc M d Z -> exists! Q : C n d, @is_current_intersection S T hPair Z Q.
Proof.
move=> hZ hZL.
have hSupp := @slice_local_fibre_support R h2 M n d
  f (lip f) (Product S T) hPair 0 Z hZ.
pose P := sign *: Z.
have h0 : Loc M d (0 : C M d).
  by move=> gamma; rewrite linear0; exact: flat_current_zero.
have hP : Loc M d P.
  have h := @locally_flat_current_linear_combination R h2 M d (Full M) (hFull M) sign Z 0 hZL h0.
  by rewrite addr0 in h.
have hSP := @current_support_linear_union R h2 M d (Full M) (hFull M) sign Z 0.
rewrite addr0 in hSP.
have hDiag x : Spt M d P x -> g (p x)=x.
  move=> hx; have hX : Spt M d Z x.
    case: (hSP x hx)=> // hz.
    exfalso; exact: ((@current_empty_support_iff_zero R h2 M d (Full M) (hFull M) 0).2 erefl x hz).
  have hKer := (hSupp x hX).1.
  have hxD : [set g w | w in setT] x by rewrite -current_intersection_kernel_diagonal.
  by case: hxD=> a _ <-; rewrite current_intersection_diagonal_section.
have [hpP [hpImage hImage]] := @current_local_support_section_recovery R h2 M n d
  p g (lip p) (lip g) P hP hDiag.
pose A := Push M n d p P hP hpP.
pose hA := (Law M n d p P hP hpP).1.
exists A; split.
  split=> //; split=> //; by exists hA, hpImage.
move=> Q [_ [_ [hQ [hpQ hQImage]]]].
apply: (@current_intersection_diagonal_injective d A Q hA hQ hpImage hpQ).
by rewrite hImage hQImage.
Qed.
End CurrentIntersectionDefinition.
