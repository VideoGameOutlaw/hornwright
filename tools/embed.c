/* Build helper: turns library files into a C header of byte arrays. */
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    FILE *f = fopen(argv[i], "rb"); if (!f) { perror(argv[i]); return 1; }
    printf("static const char lib%d[] = {", i); int c, n = 0;
    while ((c = getc(f)) != EOF) printf("%s%d,", n++ % 24 ? "" : "\n", c > 127 ? c - 256 : c);
    printf("0};\n"); fclose(f);
  }
  printf("static const struct { const char *name, *text; unsigned long len; } libs[] = {\n");
  for (int i = 1; i < argc; i++) {
    const char *b = strrchr(argv[i], '/'); b = b ? b + 1 : argv[i];
    printf("  {\"%.*s\", lib%d, sizeof lib%d - 1},\n", (int)(strlen(b) - 3), b, i, i);
  }
  printf("};\n"); return 0;
}
