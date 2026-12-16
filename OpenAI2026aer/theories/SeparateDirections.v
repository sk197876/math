(** OpenAI (2026), Lemma 2.7. Reduction of simultaneous
    comparisons of normal vectors to scalar comparisons. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities Hom EuclideanCubeRadius EuclideanCoordinateMetric.
From OpenAI2026aer Require Import SeparateSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparateDirections.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation H := (Hom E R^o).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hB).
Variable J : finType.
Local Notation slopes := 'I_(#|J|).+1.

(** Source for [aer_coordinate_directions]: blueprint lt:config,
    joint multiplicities. Adjoin a coordinate using each of
    the integral slopes. For every family of differences one
    of the resulting projections controls all its coordinates. *)
Lemma aer_coordinate_directions (l : seq 'I_k) :
  exists (d : nat) (p : 'I_d -> H) (L K : R),
    [ /\ 0 < L, 0 < K, (forall i x, `|p i x| <= L*N x) &
    forall x : J -> E, exists i, forall j u, u \in l ->
      `|x j u| <= K * `|p i (x j)| ].
Proof.
elim: l=> [|u l [I [p [L [K [lp kp high low]]]]]].
- exists 1%N,(fun _ => 0),1,1; split; try exact: ltr01.
  + by move=> i x; rewrite hom_zeroE normr0 mul1r inner_norm_nonnegative.
  by move=> x; exists ord0=> j v; rewrite in_nil.
have lin : linear (fun x : E => (x u : R^o)).
  by move=> a x y; rewrite !ffunE.
pose q := @HomMap R E R^o (fun x => x u) (asboolT lin).
pose d := ((#|J|)%:R : R).
have dn : 0 <= d := ler0n _ _.
pose T := [the finType of ('I_I * slopes)%type].
pose F := fun i : T => p i.1 + (i.2)%:R *: q.
exists #|T|,(fun i => F (enum_val i)), (L+d), (2+K*(1+d*2)); split.
- apply: (lt_le_trans lp); by rewrite lerDl.
- have z : 0 < (2:R) by rewrite ltr0n.
  apply: (lt_le_trans z); rewrite lerDl.
  exact (mulr_ge0 (ltW kp) (addr_ge0 ler01 (mulr_ge0 dn (ltW z)))).
- move=> z x; case: (enum_val z)=> i t; rewrite /F; rewrite hom_addE hom_scaleE /=.
  apply: (le_trans (ler_normD _ _)).
  rewrite mulrDl normrM normr_nat.
  apply: (lerD (high i x)); apply: ler_pM; first exact: ler0n.
  + exact: normr_ge0.
  + by rewrite /d ler_nat -ltnS; exact: ltn_ord.
  exact: euclidean_coordinate_norm_bound.
move=> x; have [i lo] := low x.
have [t good] := aer_common_slope (fun j => p i (x j)) (fun j => x j u).
exists (enum_rank (i,t))=> j v; rewrite enum_rankK /F hom_addE hom_scaleE /= in_cons mulrDl.
move=> /orP [/eqP ->|vl].
- apply: (le_trans (good j)); rewrite lerDl.
  by apply: mulr_ge0; [apply: mulr_ge0; [exact: ltW kp|]|exact: normr_ge0];
    apply: addr_ge0=> //; exact: mulr_ge0 dn (ler0n R 2).
have h := ler_wpM2l (ltW kp) (aer_slope_bound (good j)).
rewrite mulrA in h.
apply: (le_trans (le_trans (lo j v vl) h)); rewrite lerDr.
exact: mulr_ge0 (ler0n R 2) (normr_ge0 _).
Qed.
(** Source for [aer_separate_directions]: blueprint lt:config,
    joint multiplicities. Choose the family before the vectors.
    A single member then controls all their lengths. *)
Theorem aer_separate_directions :
  exists (d : nat) (p : 'I_d -> H) (L K : R),
    [ /\ 0 < L, 0 < K, (forall i x, `|p i x| <= L*N x) &
    forall x : J -> E, exists i, forall j, N (x j) <= K * `|p i (x j)| ].
Proof.
have [d [p [L [K [lp kp high low]]]]] := aer_coordinate_directions (enum 'I_k).
pose a := Num.sqrt (k%:R : R).
have an : 0 <= a := sqrtr_ge0 _.
exists d,p,L,(1+a*K); split=> //.
- apply: (lt_le_trans ltr01); rewrite lerDl; exact: mulr_ge0 an (ltW kp).
move=> x; have [i lo] := low x.
exists i=> j.
have bd u := lo j u (mem_enum _ _).
have hn := mulr_ge0 (ltW kp) (normr_ge0 (p i (x j))).
have hi := euclidean_coordinate_cube_norm_bound hn bd.
rewrite mulrDl mul1r -mulrA.
by apply: (le_trans hi); rewrite lerDr normr_ge0.
Qed.
End SeparateDirections.
